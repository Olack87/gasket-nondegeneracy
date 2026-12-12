import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Canonical Sierpiński gaskets of arbitrary dimension and level

Checked with Lean 4.32.0 and Mathlib v4.32.0. No project imports are required.

* `neighbor_sum_nondegeneracy` states the result directly with no custom
  definitions in the hypotheses or conclusion. Start there to audit the model.
* `GraphHarmonic` is the unnormalized unit-conductance equation. `graph_iff`
  identifies it with the fixed point equation for the averaging operator.
* `cell_mean` proves the sign comparison for differences of harmonic coordinates.
* `extension_apply` identifies the explicit matrix with restriction of any
  harmonic function to the ordered vertices of the cell.
* `eigenvalue_pos`, `determinant_pos`, `extension_bijective` and `nondegeneracy`
  are the main first-level results. `word_constant` treats arbitrary products.

The results concern the canonical finite graph definition. Vectors are functions
on a finite index type. A function on a mass slice is represented by any extension
to all natural vectors. Neither its hypotheses nor the conclusion constrain the
values on other slices. The proof uses a geometric upper bound for the Green sums
and a left eigenvector calculation equivalent to column diagonal dominance.

To recheck with any Lake project pinned to this Lean and Mathlib version, run
`lake env lean GasketNondegeneracy.lean` with the appropriate relative file path.
-/

set_option autoImplicit false

noncomputable section
namespace Gasket
set_option linter.unusedSectionVars false
open Finset

/-! ## Coordinates and averaging -/
section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
abbrev V (I : Type) := I → ℕ
abbrev Fn (I : Type) := V I → ℝ

def mass (z : V I) := ∑ i, z i
def inc (x : V I) (a : I) : V I := fun i => x i + if i = a then 1 else 0
def corner (k : ℕ) (p : I) : V I := fun j => if j = p then k else 0
def move (z : V I) (a b : I) : V I := fun i =>
  if z a = 0 then z i else (z i - if i = a then 1 else 0) + if i = b then 1 else 0
def flip (p q : I) (z : V I) : V I := fun i => z (Equiv.swap p q i)
def avg (v : I → ℝ) : ℝ := (∑ i, v i) / Fintype.card I
def walk (f : Fn I) : Fn I := fun z => avg fun a => avg fun b => f (move z a b)
def D (f : Fn I) (x : V I) (i : I) := f (inc x i) - avg (fun j => f (inc x j))
def Harmonic (k : ℕ) (f : Fn I) : Prop :=
  ∀ z, mass z = k → (∀ p, z ≠ corner k p) → f z = walk f z

variable {p q i a b : I} {x z : V I} {k : ℕ} {f g : Fn I}

lemma cardPos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
@[simp] lemma avg_const (c : ℝ) : avg (I := I) (fun _ => c) = c := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (cardPos (I := I)).ne'
lemma avg_sub (u v : I → ℝ) :
    avg (fun i => u i - v i) = avg u - avg v := by
  simp only [avg, sum_sub_distrib, sub_div]
lemma avg_add (u v : I → ℝ) :
    avg (fun i => u i + v i) = avg u + avg v := by
  simp only [avg, sum_add_distrib, add_div]
lemma avg_comm (F : I → I → ℝ) :
    (avg fun i => avg fun j => F i j) = avg fun j => avg fun i => F i j := by
  simp only [avg, ← sum_div]
  rw [sum_comm]
lemma avg_le {u v : I → ℝ} (h : ∀ i, u i ≤ v i) : avg u ≤ avg v :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (cardPos (I := I)).le
lemma avg_lt {u v : I → ℝ} (h : ∀ i, u i ≤ v i) (a : I) (ha : u a < v a) :
    avg u < avg v :=
  div_lt_div_of_pos_right (sum_lt_sum (fun i _ => h i) ⟨a, mem_univ _, ha⟩) cardPos
lemma avg_nonpos {u : I → ℝ} (h : ∀ i, u i ≤ 0) : avg u ≤ 0 :=
  (avg_le (v := fun _ => 0) h).trans_eq (avg_const _)
lemma avg_nonneg {u : I → ℝ} (h : ∀ i, 0 ≤ u i) : 0 ≤ avg u :=
  (avg_const (I := I) 0).symm.le.trans (avg_le h)

@[simp] lemma mass_corner (k : ℕ) (p : I) : mass (corner k p) = k := by
  simp [mass, corner]
@[simp] lemma mass_inc (x : V I) (i : I) : mass (inc x i) = mass x + 1 := by
  simp [mass, inc, sum_add_distrib]
@[simp] lemma mass_flip (p q : I) (x : V I) : mass (flip p q x) = mass x :=
  Equiv.sum_comp (Equiv.swap p q) x
@[simp] lemma move_self (z : V I) (a : I) : move z a a = z := by
  funext i
  by_cases h : i = a <;> simp [move, h]; omega
lemma move_empty (h : z a = 0) (b : I) : move z a b = z := by
  funext i; simp [move,h]
lemma move_dec (h : z a ≠ 0) (b : I) :
    move z a b = inc (fun i => z i - if i = a then 1 else 0) b := by
  funext i; simp [move, h, inc]
lemma restore (h : z a ≠ 0) :
    inc (fun i => z i - if i = a then 1 else 0) a = z := by
  rw [← move_dec h, move_self]
@[simp] lemma mass_move (z : V I) (a b : I) : mass (move z a b) = mass z := by
  by_cases h : z a = 0
  · rw [move_empty h]
  · rw [move_dec h, mass_inc, ← mass_inc _ a, restore h]
lemma le_mass (z : V I) (i : I) : z i ≤ mass z :=
  single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ i)
lemma exists_src (h : z p < mass z) : ∃ a, a ≠ p ∧ z a ≠ 0 := by
  by_contra! h'
  exact h.ne (sum_eq_single p (fun b _ hb => h' b hb) (by simp)).symm
lemma corner_of_eq (h : z p = mass z) : z = corner (mass z) p := by
  funext j
  by_cases hj : j = p
  · simp [corner,hj,h]
  · have hs : ∑ i ∈ univ.erase p, z i = 0 := by
      have hh := sum_erase_add univ z (mem_univ p)
      change _ + _ = mass z at hh
      omega
    simpa [corner, hj] using
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs j (by simp [hj])
lemma flip_eq (h : z p = z q) : flip p q z = z := by
  funext j
  by_cases hp : j = p
  · simp [flip,hp,h]
  by_cases hq : j = q
  · simp [flip,hq,h]
  simp [flip, Equiv.swap_apply_def, hp, hq]
lemma flip_inc (p q i : I) (x : V I) :
    flip p q (inc x i) = inc (flip p q x) (Equiv.swap p q i) := by
  funext j
  have E : Equiv.swap p q j = i ↔ j = Equiv.swap p q i :=
    (Equiv.swap p q).apply_eq_iff_eq_symm_apply
  simp only [flip, inc, E]
lemma flip_move (p q a b : I) (z : V I) :
    move (flip p q z) (Equiv.swap p q a) (Equiv.swap p q b) = flip p q (move z a b) := by
  funext i
  have E (r : I) : Equiv.swap p q i = r ↔ i = Equiv.swap p q r :=
    (Equiv.swap p q).apply_eq_iff_eq_symm_apply
  simp [move, flip, E]
lemma move_inc (ha : x a ≠ 0) (b i : I) :
    move (inc x i) a b = inc (move x a b) i := by
  funext j
  have h : inc x i a ≠ 0 := by simp [inc,ha]
  rw [move_dec h, move_dec ha]
  simp only [inc]
  by_cases e : j = a
  · subst j; split_ifs <;> omega
  · simp only [if_neg e]; omega
lemma move_cross (hx : z q < z p) (h : move z a b p < move z a b q) :
    a = p ∧ b = q ∧ move z a b = flip p q z := by
  have hpq : p ≠ q := by rintro rfl; omega
  have ha : z a ≠ 0 := by intro ha; rw [move_empty ha] at h; omega
  simp only [move, if_neg ha] at h
  have e : p = a := by
    by_contra e; simp only [if_neg e] at h; split_ifs at h <;> omega
  have e' : q = b := by
    by_contra e'; simp only [if_neg e'] at h; split_ifs at h <;> omega
  subst a; subst b
  simp [hpq,hpq.symm] at h
  have he : z p = z q + 1 := by omega
  refine ⟨rfl,rfl,?_⟩
  funext j
  by_cases h₁ : j = p
  · subst j; simp [move,flip,hpq, he]
  by_cases h₂ : j = q
  · subst j; simp [move,flip,hpq.symm, he]
  simp [move,flip,ha,Equiv.swap_apply_def,h₁,h₂]
end

/-! ## Averaging preserves the two comparison inequalities -/
section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {p q i a b : I} {x z : V I} {k : ℕ} {f g : Fn I}


/- The cancellation pairs the crossing p → q with p → p. -/
lemma cross_avg (hpq : p ≠ q) (hx : x q < x p) (v : V I → ℝ)
    (hv : ∀ y, y q ≤ y p → v y ≤ 0) (hc : v (flip p q x) + v x ≤ 0) (a : I) :
    avg (fun b => v (move x a b)) ≤ 0 := by
  by_cases h : ∀ b, move x a b q ≤ move x a b p
  · exact avg_nonpos fun b => hv _ (h b)
  push Not at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨rfl,rfl,he⟩ := move_cross hx hb
  apply div_nonpos_of_nonpos_of_nonneg _ cardPos.le
  let w := fun b => v (move x a b)
  have he' : w b + w a ≤ 0 := by simpa [w,he] using hc
  have hn : ∑ j ∈ (univ.erase b).erase a, w j ≤ 0 := by
    refine sum_nonpos fun j hj => hv _ ?_
    by_contra! h'
    exact (mem_erase.mp (mem_erase.mp hj).2).1 (move_cross hx h').2.1
  change ∑ j, w j ≤ 0
  rw [← sum_erase_add _ w (mem_univ b), ← sum_erase_add _ w (show a ∈ univ.erase b by simp [hpq])]
  linarith

def OddPair (p q : I) (f : Fn I) : Prop := ∀ z, f (flip p q z) = -f z
structure Cone (p q : I) (f : Fn I) : Prop where
  odd : OddPair p q f
  scalar : ∀ z, z q ≤ z p → 0 ≤ f z
  cell : ∀ x, x q ≤ x p → ∀ i, i ≠ p → D f x i ≤ 0

lemma OddPair.zero (hf : OddPair p q f) (h : z p = z q) : f z = 0 := by
  have e := hf z
  rw [flip_eq h] at e
  linarith
lemma avg_perm (σ : Equiv.Perm I) (v : I → ℝ) :
    avg (fun i => v (σ i)) = avg v := by
  unfold avg; rw [Equiv.sum_comp]
lemma avg_neg (v : I → ℝ) : avg (fun i => -v i) = -avg v := by
  simp [avg,sum_neg_distrib,neg_div]
lemma OddPair.step (hf : OddPair p q f) : OddPair p q (walk f) := by
  intro z
  unfold walk
  rw [← avg_perm (Equiv.swap p q) (fun a => avg (fun b => f (move (flip p q z) a b)))]
  rw [← avg_neg]
  congr 1; funext a
  rw [← avg_perm (Equiv.swap p q) (fun b => f (move (flip p q z) (Equiv.swap p q a) b))]
  simp only [flip_move,hf _,avg_neg]

lemma OddPair.cell_flip (hf : OddPair p q f) (x : V I) :
    avg (fun j => f (inc (flip p q x) j)) = -avg (fun j => f (inc x j)) := by
  rw [← avg_perm (Equiv.swap p q) (fun j => f (inc (flip p q x) j))]
  simp only [← flip_inc, hf _, avg_neg]
lemma OddPair.mean_zero (hf : OddPair p q f) (hx : x p = x q) :
    avg (fun j => f (inc x j)) = 0 := by
  have e := hf.cell_flip x
  rw [flip_eq hx] at e
  linarith
lemma OddPair.D_flip (hf : OddPair p q f) (x : V I) (i : I) :
    D f (flip p q x) i = - D f x (Equiv.swap p q i) := by
  have he := flip_inc p q (Equiv.swap p q i) x
  simp only [Equiv.swap_apply_self] at he
  unfold D
  rw [hf.cell_flip, ← he, hf _]
  ring

lemma Cone.step_scalar (hpq : p ≠ q) (hf : Cone p q f) (z : V I)
    (hz : z q ≤ z p) : 0 ≤ walk f z := by
  rcases hz.eq_or_lt with he|hl
  · exact (hf.odd.step.zero he.symm).symm.le
  apply avg_nonneg
  intro a
  have h := cross_avg hpq hl (fun y => -f y) (fun y hy => neg_nonpos.mpr (hf.scalar y hy))
    (by rw [hf.odd _]; linarith) a
  rw [avg_neg] at h
  exact neg_nonpos.mp h

lemma sum_D (f : Fn I) (x : V I) : ∑ i, D f x i = 0 := by
  simp only [D, avg, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (cardPos (I := I)).ne', sub_self]
lemma Cone.peak (hf : Cone p q f) (hx : x q ≤ x p) : 0 ≤ D f x p := by
  have h : ∑ i ∈ univ.erase p, D f x i ≤ 0 :=
    sum_nonpos fun i hi => hf.cell x hx _ (mem_erase.mp hi).1
  rw [sum_erase_eq_sub (mem_univ p),sum_D] at h
  linarith
lemma D_avg (F : I → Fn I) (x : V I) (i : I) :
    D (fun z => avg (fun b => F b z)) x i = avg (fun b => D (F b) x i) := by
  simp only [D,avg_sub]
  rw [avg_comm (fun j b => F b (inc x j))]

def stepFrom (f : Fn I) (a : I) : Fn I := fun z => avg fun b => f (move z a b)
lemma empty_step (ha : x a = 0) (f : Fn I) (j : I) :
    stepFrom f a (inc x j) = f (inc x j) - if j = a then D f x a else 0 := by
  by_cases hj : j = a
  · subst j
    have e (b : I) : move (inc x a) a b = inc x b := by
      funext i
      by_cases hi : i = a <;> simp [move,inc,hi]
    simp [stepFrom,e,D]
  · have h : inc x j a = 0 := by simp [inc,ha,Ne.symm hj]
    simp only [stepFrom,move_empty h,avg_const,if_neg hj,sub_zero]
lemma empty_D (ha : x a = 0) (f : Fn I) (i : I) :
    D (stepFrom f a) x i =
    (D f x i - if i = a then D f x a else 0) + D f x a / Fintype.card I := by
  unfold D
  simp only [empty_step ha,avg_sub]
  rw [show (avg fun j => if j = a then D f x a else 0) = D f x a / Fintype.card I by simp [avg]]
  unfold D; ring

lemma Cone.step (hpq : p ≠ q) (hf : Cone p q f) : Cone p q (walk f) := by
  refine ⟨hf.odd.step, hf.step_scalar hpq, ?_⟩
  intro x hx i hi
  rcases hx.eq_or_lt with he|hl
  · unfold D
    rw [hf.odd.step.mean_zero he.symm,sub_zero]
    have h : inc x i p ≤ inc x i q := by simp [inc,Ne.symm hi, he]
    have hh := hf.step_scalar hpq (flip p q (inc x i)) (by simpa [flip] using h)
    rw [hf.odd.step _] at hh
    exact neg_nonneg.mp hh
  change D (fun z => avg fun a => stepFrom f a z) x i ≤ 0
  rw [D_avg (stepFrom f)]
  apply avg_nonpos
  intro a
  by_cases ha : x a = 0
  · have hap : a ≠ p := by rintro rfl; omega
    rw [empty_D ha]
    have h := hf.cell x hl.le a hap
    apply add_nonpos _ (div_nonpos_of_nonpos_of_nonneg h cardPos.le)
    split
    · subst i; exact sub_nonpos.mpr le_rfl
    · simpa using hf.cell x hl.le i hi
  · have hc : D f (flip p q x) i + D f x i ≤ 0 := by
      rw [hf.odd.D_flip]
      by_cases h : i = q
      · subst i; rw [Equiv.swap_apply_right]
        exact add_nonpos (neg_nonpos.mpr (hf.peak hl.le)) (hf.cell x hl.le _ hi)
      · simp [Equiv.swap_apply_def,hi,h]
    have E (j : I) : stepFrom f a (inc x j) = avg (fun b => f (inc (move x a b) j)) := by
      simp only [stepFrom,move_inc ha]
    unfold D
    simp only [E]
    rw [avg_comm (fun j b => f (inc (move x a b) j)), ← avg_sub]
    exact cross_avg hpq hl (fun y => D f y i) (fun y hy => hf.cell y hy i hi) hc a
end

/-! ## Heat iterates and the first strict comparison -/
section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {p q i a b : I} {x z : V I} {k : ℕ} {f g : Fn I}


/- We use the same source simultaneously on all mass slices. -/
def src (p q : I) (z : V I) : ℝ :=
  (if z p = mass z then 1 else 0) - (if z q = mass z then 1 else 0)
def heat (p q : I) : ℕ → Fn I
  | 0 => src p q
  | t+1 => walk (heat p q t)
def accum (p q : I) (t : ℕ) (z : V I) := ∑ j ∈ range t, heat p q j z

lemma src_cone (_hpq : p ≠ q) : Cone p q (src p q) := by
  constructor
  · intro z
    simp only [src,mass_flip,flip,Equiv.swap_apply_left,Equiv.swap_apply_right]
    ring
  · intro z hz
    unfold src; have := le_mass z p
    split_ifs <;> norm_num
    omega
  · intro x hx i hi
    have e (j : I) : inc x j p = mass (inc x j) ↔ j = p ∧ x p = mass x := by
      have := le_mass x p
      rw [mass_inc]; unfold inc
      by_cases hj : j = p
      · simp [hj]
      · simp [hj,Ne.symm hj]; omega
    have d (j : I) : inc x j q = mass (inc x j) ↔ j = q ∧ x q = mass x := by
      have := le_mass x q
      rw [mass_inc]; unfold inc
      by_cases hj : j = q
      · simp [hj]
      · simp [hj,Ne.symm hj]; omega
    by_cases h : x q = mass x
    · have h' : x p = mass x := le_antisymm (le_mass x p) (h.symm.le.trans hx)
      simp only [D,src,e,d,h,h',and_true]
      simp [avg,hi,sum_sub_distrib]
      split <;> norm_num
    · have hn (j : I) : 0 ≤ src p q (inc x j) := by
        simp only [src,e,d,h,and_false,if_false,sub_zero]
        split <;> norm_num
      unfold D
      apply sub_nonpos.mpr
      exact le_trans (by simp only [src,e,d]; simp [hi,h]) (avg_nonneg hn)

lemma heat_cone (hpq : p ≠ q) (t : ℕ) : Cone p q (heat p q t) := by
  induction t with
  | zero => exact src_cone hpq
  | succ t ih => exact ih.step hpq

lemma move_le (z : V I) (a b j : I) : move z a b j ≤ z j + 1 := by
  unfold move; split_ifs <;> omega
lemma move_to (ha : z a ≠ 0) (hap : a ≠ p) : move z a p p = z p + 1 := by
  simp [move, ha,hap.symm]

lemma heat_zero (t : ℕ) (hp : z p + t < mass z) (hq : z q + t < mass z) :
    heat p q t z = 0 := by
  induction t generalizing z with
  | zero => simp [heat,src,show z p ≠ mass z by omega,show z q ≠ mass z by omega]
  | succ t ih =>
    have h (a b : I) : heat p q t (move z a b) = 0 :=
      ih (by rw [mass_move]; have := move_le z a b p; omega)
         (by rw [mass_move]; have := move_le z a b q; omega)
    simp only [heat,walk,h,avg_const]

lemma avg_pos {u : I → ℝ} (h : ∀ i, 0 ≤ u i) (a : I) (ha : 0 < u a) : 0 < avg u :=
  (avg_const (I := I) 0).symm.trans_lt (avg_lt h a ha)

lemma heat_front (hpq : p ≠ q) (t : ℕ) (hp : z p + t = mass z) (hq : z q < z p) :
    0 < heat p q t z := by
  induction t generalizing z with
  | zero =>
    simp [heat,src,show z p = mass z by omega,show z q ≠ mass z by omega]
  | succ t ih =>
    obtain ⟨a,hap,ha⟩ := exists_src (show z p < mass z by omega)
    have h (u v : I) : 0 ≤ heat p q t (move z u v) := by
      by_cases he : move z u v q ≤ move z u v p
      · exact (heat_cone hpq t).scalar _ he
      · have hb := move_le z u v q
        exact (heat_zero t (by rw [mass_move]; omega) (by rw [mass_move]; omega)).symm.le
    rw [heat,walk]
    apply avg_pos (fun u => avg_nonneg (h u)) a
    apply avg_pos (h a) p
    exact ih (by rw [mass_move,move_to ha hap]; omega)
      (by rw [move_to ha hap]; have := move_le z a p q; omega)

/-- The first time a corner can be reached from this cell, centering
gives a strict sign for q and, in the strict chamber, every i ≠ p. -/
lemma heat_strict (hpq : p ≠ q) (hx : x q ≤ x p) (hi : i ≠ p)
    (hs : i = q ∨ x q < x p) :
    D (heat p q (mass x - x p)) x i < 0 := by
  let t := mass x - x p
  have ht : x p + t = mass x := Nat.add_sub_of_le (le_mass x p)
  have hp : 0 < heat p q t (inc x p) := by
    apply heat_front hpq
    · simp [inc]; omega
    · simp [inc,hpq.symm]; omega
  change D (heat p q t) x i < 0
  rcases hx.eq_or_lt with he|hl
  · have h : i = q := hs.resolve_right (by omega)
    subst i
    have hodd := (heat_cone hpq t).odd
    have H := hodd (inc x p)
    rw [flip_inc,flip_eq he.symm,Equiv.swap_apply_left] at H
    unfold D
    rw [hodd.mean_zero he.symm,H]
    linarith
  · have H (j : I) (hj : j ≠ p) : heat p q t (inc x j) = 0 := by
      apply heat_zero
      · rw [mass_inc]; simp [inc,hj.symm]; omega
      · rw [mass_inc]; unfold inc; split <;> omega
    unfold D
    rw [H _ hi]
    apply sub_neg.mpr
    apply avg_pos _ p hp
    intro j
    by_cases hj : j = p
    · subst j; exact hp.le
    · exact (H j hj).symm.le

lemma accum_succ (p q : I) (t : ℕ) (z : V I) :
    accum p q (t+1) z = accum p q t z + heat p q t z := sum_range_succ _ _
lemma accum_odd (hpq : p ≠ q) (t : ℕ) : OddPair p q (accum p q t) := by
  intro z
  simp only [accum,fun j => (heat_cone hpq j).odd z,sum_neg_distrib]
lemma walk_add (f g : Fn I) :
    walk (fun z => f z + g z) = fun z => walk f z + walk g z := by
  funext z; simp only [walk,avg_add]
lemma accum_rec (p q : I) (t : ℕ) (z : V I) :
    accum p q (t+1) z = walk (accum p q t) z + src p q z := by
  induction t with
  | zero => simp [accum,heat,walk,avg_const]
  | succ t ih =>
    rw [accum_succ, ih, show accum p q (t+1) = fun y => accum p q t y + heat p q t y from
      funext (accum_succ p q t), walk_add, heat]
    ring

lemma accum_mono (hpq : p ≠ q) (hz : z q ≤ z p) : Monotone (fun t => accum p q t z) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [accum_succ]
  exact le_add_of_nonneg_right ((heat_cone hpq t).scalar z hz)

lemma D_succ (p q : I) (t : ℕ) (x : V I) (i : I) :
    D (accum p q (t+1)) x i = D (accum p q t) x i + D (heat p q t) x i := by
  simp only [D,accum_succ,avg_add]; ring
lemma D_anti (hpq : p ≠ q) (hx : x q ≤ x p) (hi : i ≠ p) :
    Antitone (fun t => D (accum p q t) x i) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [D_succ]
  exact add_le_of_nonpos_right ((heat_cone hpq t).cell x hx i hi)
end

/-! ## Convergence of the Green sums -/
section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {p q i a b : I} {x z : V I} {k : ℕ} {f g : Fn I}


open Filter Topology

lemma avg_one_term {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (j : I) :
    u j / Fintype.card I ≤ avg u :=
  div_le_div_of_nonneg_right (single_le_sum (fun i _ => hu i) (mem_univ j)) cardPos.le

/- Instead of appealing to a spectral convergence theorem, bound the
partial sums by the elementary barrier R^k - R^(z q). -/
lemma accum_bound (hpq : p ≠ q) (t : ℕ) (z : V I) :
    let R : ℝ := 2 * Fintype.card I * Fintype.card I
    accum p q t z ≤ R ^ mass z - R ^ z q := by
  let n : ℝ := Fintype.card I
  let R := 2 * n * n
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hr : 1 ≤ R := by unfold R; nlinarith
  change accum p q t z ≤ R ^ mass z - R ^ z q
  induction t generalizing z with
  | zero =>
    simp only [accum,range_zero,sum_empty]
    exact sub_nonneg.mpr (pow_le_pow_right₀ hr (le_mass z q))
  | succ t ih =>
    by_cases hz : z p ≤ z q
    · have h := (accum_mono hpq (z := flip p q z) (by simpa [flip] using hz))
        (Nat.zero_le (t+1))
      simp only [accum_odd hpq (t+1) z] at h
      simp only [accum,range_zero,sum_empty] at h
      exact (neg_nonneg.mp h).trans (sub_nonneg.mpr (pow_le_pow_right₀ hr (le_mass z q)))
    let u := fun a b => R ^ mass z - accum p q t (move z a b)
    have h0 (a b : I) : R ^ move z a b q ≤ u a b := by
      have h := ih (move z a b)
      rw [mass_move] at h
      exact le_sub_comm.mp h
    have hu (a b : I) : 0 ≤ u a b := (zero_le_one.trans (one_le_pow₀ hr)).trans (h0 a b)
    have h1 := (avg_one_term (hu p) q)
    have h2 := avg_one_term (u := fun a => avg (u a)) (fun a => avg_nonneg (hu a)) p
    have h3 := h0 p q
    rw [move_to (show z p ≠ 0 by omega) hpq,pow_succ] at h3
    have h4 : 2 * R ^ z q ≤ R ^ z q * R / n / n := by
      have hn' : 0 < n := by linarith
      unfold R; apply le_of_eq; field_simp
    have h5 : 2 * R ^ z q ≤ avg (fun a => avg (u a)) :=
      h4.trans ((div_le_div_of_nonneg_right
        ((div_le_div_of_nonneg_right h3 cardPos.le).trans h1) cardPos.le).trans h2)
    simp only [u,avg_sub,avg_const] at h5
    have hs : src p q z ≤ 1 := by unfold src; split_ifs <;> norm_num
    rw [accum_rec,walk]
    linarith [one_le_pow₀ hr (n := z q)]

lemma limit_exists (hpq : p ≠ q) (z : V I) :
    ∃ r : ℝ, Tendsto (fun t => accum p q t z) atTop (𝓝 r) := by
  have H (y : V I) (hy : y q ≤ y p) :
      ∃ r : ℝ, Tendsto (fun t => accum p q t y) atTop (𝓝 r) := by
    refine ⟨_,tendsto_atTop_ciSup (accum_mono hpq hy) ?_⟩
    let R : ℝ := 2 * Fintype.card I * Fintype.card I
    refine ⟨R ^ mass y - R ^ y q,?_⟩
    rintro _ ⟨t,rfl⟩
    exact accum_bound hpq t y
  rcases le_total (z q) (z p) with h|h
  · exact H z h
  · obtain ⟨r,hr⟩ := H (flip p q z) (by simpa [flip] using h)
    refine ⟨-r,?_⟩
    simpa only [fun t => accum_odd hpq t z, neg_neg] using hr.neg

def potential (p q : I) (z : V I) : ℝ :=
  if h : p ≠ q then (limit_exists h z).choose else 0
lemma potential_lim (hpq : p ≠ q) (z : V I) :
    Tendsto (fun t => accum p q t z) atTop (𝓝 (potential p q z)) := by
  rw [potential,dif_pos hpq]; exact (limit_exists hpq z).choose_spec
lemma tend_avg {F : ℕ → I → ℝ} {v : I → ℝ}
    (h : ∀ i, Tendsto (fun t => F t i) atTop (𝓝 (v i))) :
    Tendsto (fun t => avg (F t)) atTop (𝓝 (avg v)) :=
  (tendsto_finsetSum (f := fun i t => F t i) univ (fun i _ => h i)).div_const _

lemma potential_odd (hpq : p ≠ q) : OddPair p q (potential p q) := by
  intro z
  apply tendsto_nhds_unique (potential_lim hpq (flip p q z))
  simp only [fun t => accum_odd hpq t z]
  exact (potential_lim hpq z).neg

lemma potential_harmonic (hpq : p ≠ q) (k : ℕ) : Harmonic k (potential p q) := by
  intro z hz hn
  have h (i : I) : z i ≠ mass z := fun e => hn i (by rw [← hz]; exact corner_of_eq e)
  have he (t : ℕ) : accum p q (t+1) z = walk (accum p q t) z := by
    rw [accum_rec]; simp [src,h]
  have hl := (potential_lim hpq z).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,he] at hl
  apply tendsto_nhds_unique hl
  unfold walk
  apply tend_avg; intro a; apply tend_avg; intro b
  exact potential_lim hpq _

lemma potential_pos (hpq : p ≠ q) (hk : 0 < k) : 0 < potential p q (corner k p) := by
  have hz : corner k p q ≤ corner k p p := by simp [corner,hpq.symm]
  have h := (accum_mono hpq hz).ge_of_tendsto (potential_lim hpq _) 1
  apply lt_of_lt_of_le _ h
  simp only [accum,sum_range_one,heat,src,mass_corner]
  simp [corner,hpq.symm, hk.ne]

lemma potential_D (hpq : p ≠ q) (hx : x q ≤ x p) (hi : i ≠ p) (t : ℕ) :
    D (potential p q) x i ≤ D (accum p q t) x i := by
  have hl : Tendsto (fun j => D (accum p q j) x i) atTop (𝓝 (D (potential p q) x i)) := by
    unfold D
    apply (potential_lim hpq (inc x i)).sub
    apply tend_avg; intro j; exact potential_lim hpq _
  exact le_of_tendsto hl ((eventually_ge_atTop t).mono fun _ h => D_anti hpq hx hi h)
lemma potential_strict (hpq : p ≠ q) (hx : x q ≤ x p) (hi : i ≠ p)
    (hs : i = q ∨ x q < x p) : D (potential p q) x i < 0 := by
  let t := mass x - x p
  apply lt_of_le_of_lt (potential_D hpq hx hi (t+1))
  rw [D_succ]
  have h := D_anti hpq hx hi (Nat.zero_le t)
  have hn : D (accum p q t) x i ≤ 0 := by simpa [D,accum,avg_const] using h
  exact add_neg_of_nonpos_of_neg hn (heat_strict hpq hx hi hs)
end

/-! ## The Dirichlet problem and normalized corner differences -/
section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {p q i a b : I} {x z : V I} {k : ℕ} {f g : Fn I}


/- The maximum principle and the Dirichlet problem. -/
lemma slice_max (f : Fn I) (k : ℕ) :
    ∃ z, mass z = k ∧ ∀ y, mass y = k → f y ≤ f z := by
  let S := {z : V I // mass z = k}
  let toBox : S → I → Fin (k+1) :=
    fun z j => ⟨z.val j, Nat.lt_succ_of_le ((le_mass z.val j).trans_eq z.property)⟩
  have hinj : Function.Injective toBox := by
    intro x y he
    apply Subtype.ext; funext j
    exact congrArg Fin.val (congrFun he j)
  letI : Finite S := Finite.of_injective toBox hinj
  letI : Fintype S := Fintype.ofFinite S
  letI : Nonempty S := ⟨⟨corner k (Classical.arbitrary I),mass_corner _ _⟩⟩
  obtain ⟨u,_,hu⟩ := exists_max_image (univ : Finset S) (fun u => f u.val) univ_nonempty
  exact ⟨u.val,u.property,fun y hy => hu ⟨y,hy⟩ (mem_univ _)⟩

lemma eq_of_avg {v : I → ℝ} {M : ℝ} (h : ∀ i, v i ≤ M) (he : M = avg v) (i : I) :
    v i = M := by
  by_contra hn
  have ht := avg_lt (v := fun _ => M) h i (lt_of_le_of_ne (h i) hn)
  rw [avg_const, ← he] at ht
  exact lt_irrefl M ht

theorem maximum (hf : Harmonic k f) (hb : ∀ i, f (corner k i) ≤ 0) :
    ∀ z, mass z = k → f z ≤ 0 := by
  obtain ⟨u,hu,hm⟩ := slice_max f k
  let p := Classical.arbitrary I
  have prop (m : ℕ) (y : V I) (hy : mass y = k) (he : f y = f u)
      (hd : k - y p = m) : f u ≤ 0 := by
    induction m generalizing y with
    | zero =>
      have h := le_mass y p
      have ey := corner_of_eq (show y p = mass y by omega)
      rw [← he,ey,hy]
      exact hb p
    | succ m ih =>
      by_cases hc : ∃ j, y = corner k j
      · obtain ⟨j,rfl⟩ := hc; exact he.symm.le.trans (hb j)
      push Not at hc
      obtain ⟨a,hap,ha⟩ := exists_src (show y p < mass y by omega)
      have hd' : f u = avg (fun a => avg (fun b => f (move y a b))) :=
        he.symm.trans (hf y hy hc)
      have hw (i j : I) : f (move y i j) ≤ f u := hm _ (by rw [mass_move,hy])
      have hav (i : I) : avg (fun b => f (move y i b)) ≤ f u :=
        (avg_le (v := fun _ => f u) (hw i)).trans_eq (avg_const _)
      have he' := eq_of_avg (hw a) (eq_of_avg hav hd' a).symm p
      exact ih (move y a p) (by rw [mass_move,hy]) he' (by rw [move_to ha hap]; omega)
  intro z hz
  exact (hm z hz).trans (prop _ u hu rfl rfl)

lemma Harmonic.sub (hf : Harmonic k f) (hg : Harmonic k g) :
    Harmonic k (fun z => f z - g z) := by
  intro z hz hn
  dsimp only
  rw [hf z hz hn,hg z hz hn]; simp only [walk,avg_sub]
lemma Harmonic.add (hf : Harmonic k f) (hg : Harmonic k g) :
    Harmonic k (fun z => f z + g z) := by
  intro z hz hn
  dsimp only
  rw [hf z hz hn,hg z hz hn,walk_add]
lemma harmonic_const (k : ℕ) (c : ℝ) : Harmonic (I := I) k (fun _ => c) := by
  intro z _ _; simp only [walk,avg_const]
lemma avg_mul (u : I → ℝ) (c : ℝ) : avg (fun i => c * u i) = c * avg u := by
  simp only [avg, ← mul_sum,mul_div_assoc]
lemma Harmonic.mul (hf : Harmonic k f) (c : ℝ) : Harmonic k (fun z => c * f z) := by
  intro z hz hn
  dsimp only
  rw [hf z hz hn]; simp only [walk,avg_mul]
lemma harmonic_sum (F : I → Fn I) (h : ∀ i, Harmonic k (F i)) :
    Harmonic k (fun z => ∑ i, F i z) := by
  suffices ∀ s : Finset I, Harmonic k (fun z => ∑ i ∈ s, F i z) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using harmonic_const (I := I) k 0
  | @insert a s ha ih => simp only [sum_insert ha]; exact (h a).add ih

theorem unique (hf : Harmonic k f) (hg : Harmonic k g)
    (hb : ∀ i, f (corner k i) = g (corner k i)) (hz : mass z = k) : f z = g z :=
  le_antisymm (sub_nonpos.mp (maximum (hf.sub hg) (fun i => sub_nonpos.mpr (hb i).le) z hz))
    (sub_nonpos.mp (maximum (hg.sub hf) (fun i => sub_nonpos.mpr (hb i).symm.le) z hz))

def dipole (k : ℕ) (p q : I) : Fn I :=
  fun z => (potential p q (corner k p))⁻¹ * potential p q z
def unit (p : I) (j : I) : ℝ := if j = p then 1 else 0
lemma dipole_harmonic (k : ℕ) (p q : I) : Harmonic k (dipole k p q) := by
  by_cases hpq : p = q
  · subst q
    have h : dipole k p p = fun _ => 0 := by
      funext y
      simp [dipole,potential]
    rw [h]
    exact harmonic_const k 0
  · exact (potential_harmonic hpq k).mul _

lemma dipole_bd (hk : 0 < k) (p q j : I) :
    dipole k p q (corner k j) = unit p j - unit q j := by
  by_cases hpq : p = q
  · subst q; simp [dipole,potential]
  have h := (potential_pos hpq hk).ne'
  by_cases hj : j = p
  · subst j; simp [dipole,unit,h,hpq]
  by_cases hj' : j = q
  · subst j
    have e : flip p q (corner k p) = corner k q := by
      funext i
      have hh : Equiv.swap p q i = p ↔ i = Equiv.swap p q p :=
        (Equiv.swap p q).apply_eq_iff_eq_symm_apply
      simp only [flip,corner,hh,Equiv.swap_apply_left]
    have he := potential_odd hpq (corner k p)
    rw [e] at he
    simp [dipole,unit,he,h,Ne.symm hpq]
  have he := (potential_odd hpq).zero
    (z := corner k j) (by simp [corner,Ne.symm hj,Ne.symm hj'])
  simp [dipole,unit,he,hj,hj']

/-- Extension exists for arbitrary real boundary values. -/
def extend (k : ℕ) (v : I → ℝ) : Fn I :=
  let q := Classical.arbitrary I
  fun z => avg v + ∑ p, (v p - avg v) * dipole k p q z
lemma extend_harmonic (k : ℕ) (v : I → ℝ) : Harmonic k (extend k v) :=
  (harmonic_const _ _).add (harmonic_sum
    (fun p z => (v p - avg v) * dipole k p (Classical.arbitrary I) z)
    (fun p => (dipole_harmonic k p _).mul _))
lemma sum_center (v : I → ℝ) : ∑ i, (v i - avg v) = 0 := by
  simp only [avg,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (cardPos (I := I)).ne', sub_self]
lemma extend_bd (hk : 0 < k) (v : I → ℝ) (j : I) : extend k v (corner k j) = v j := by
  simp only [extend,dipole_bd hk,mul_sub]
  rw [sum_sub_distrib,← sum_mul,sum_center,zero_mul,sub_zero]
  simp [unit,mul_ite]
end

/-! ## A matrix criterion for spectral stability -/
section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {p q i a b : I} {x z : V I} {k : ℕ} {f g : Fn I}


open Matrix
/-- Each column is a centered difference with the reference column q. -/
def contrast (A : Matrix I I ℝ) (p q : I) (i : I) :=
  (A i p - A i q) - avg (fun j => A j p - A j q)

def StableColumns (A : Matrix I I ℝ) (q : I) : Prop :=
  (∀ i, ∑ j, A i j = 1) ∧ ∀ p, p ≠ q →
    (∀ i, i ≠ p → contrast A p q i ≤ 0) ∧ contrast A p q q < 0

def complexify (A : Matrix I I ℝ) : Matrix I I ℂ := Matrix.of fun i j => (A i j : ℂ)
variable {A : Matrix I I ℝ} {μ : ℂ} {v : I → ℂ}

lemma sum_contrast (A : Matrix I I ℝ) (p q : I) : ∑ i, contrast A p q i = 0 := by
  let w := fun i => A i p - A i q
  change ∑ i, (w i - avg w) = 0
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,avg,mul_div_cancel₀ _ (cardPos (I := I)).ne',sub_self]

lemma stable_left (h : StableColumns A q) (hv : v ≠ 0)
    (he : ∀ j, ∑ i, (A i j : ℂ) * v i = μ * v j) : 0 < μ.re := by
  by_cases hu : μ = 1
  · simp [hu]
  have hsum : ∑ i, v i = 0 := by
    have H : (μ - 1) * (∑ i, v i) = 0 := by
      rw [sub_mul,one_mul,mul_sum]
      simp_rw [← he]
      rw [sum_comm]
      simp_rw [← sum_mul, ← Complex.ofReal_sum,h.1]
      simp
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hu)
  obtain ⟨p,_,hmax⟩ := exists_max_image univ (fun j => ‖v j - v q‖) univ_nonempty
  have hn : v p - v q ≠ 0 := by
    intro hn
    have e (i : I) : v i = v q := by
      apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      simpa [hn] using hmax i (mem_univ i)
    simp_rw [e] at hsum
    rw [sum_const,card_univ,nsmul_eq_mul] at hsum
    have hq := (mul_eq_zero.mp hsum).resolve_left
      (by exact_mod_cast (Fintype.card_ne_zero (α := I)))
    exact hv (funext fun j => (e j).trans hq)
  have hpq : p ≠ q := by rintro rfl; exact hn (sub_self _)
  let d := contrast A p q
  let w : I → ℂ := fun i => (v i - v q)/(v p - v q)
  have h0 : ∑ i, d i = 0 := sum_contrast _ _ _
  have hid : ∑ i, (d i : ℂ) * w i = μ := by
    have hw : ∑ i, (d i : ℂ) * v i = μ * (v p - v q) := by
      simp only [d,contrast,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
      rw [he,he,← mul_sum,hsum]
      ring
    simp only [w, ← mul_div_assoc, mul_sub, ← sum_div,sum_sub_distrib]
    rw [hw,← sum_mul,← Complex.ofReal_sum,h0]
    simp [hn]
  have hw (i : I) : (w i).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    unfold w; rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hn)).mpr (hmax _ (mem_univ _))
  have hl : ∑ i, d i < ∑ i, d i * (w i).re := by
    apply sum_lt_sum
    · intro i _
      by_cases hi : i = p
      · subst i; simp [w,hn]
      · have hdi : d i ≤ 0 := (h.2 p hpq).1 i hi
        nlinarith [hw i]
    · refine ⟨q,mem_univ _,?_⟩
      simpa [w,d] using (h.2 p hpq).2
  rw [← hid,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [h0] at hl; exact hl
theorem stable_spectrum (h : StableColumns A q)
    (he : (complexify A - μ • (1 : Matrix I I ℂ)).det = 0) : 0 < μ.re := by
  rw [← det_transpose, transpose_sub, transpose_smul,transpose_one] at he
  obtain ⟨v,hv,hl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hl
  apply stable_left h hv
  intro j
  exact congrFun hl j

theorem stable_eigenvalue (h : StableColumns A q)
    (he : Module.End.HasEigenvalue (complexify A).toLin' μ) : 0 < μ.re := by
  apply stable_spectrum h
  obtain ⟨v,he',hv⟩ := he.exists_hasEigenvector
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,hv,?_⟩
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero]
  exact Module.End.mem_eigenspace_iff.mp he'

lemma stable_det_shift (h : StableColumns A q) (r : ℝ) (hr : r ≤ 0) :
    (A - r • (1 : Matrix I I ℝ)).det ≠ 0 := by
  intro he
  have he' : (complexify A - (r : ℂ) • (1 : Matrix I I ℂ)).det = 0 := by
    have H := congrArg Complex.ofRealHom he
    rw [RingHom.map_det, map_zero] at H
    convert H using 2
    ext i j
    by_cases hij : i = j <;> simp [complexify,hij]
  exact (not_lt.mpr hr) (stable_spectrum h he')

theorem stable_det (h : StableColumns A q) : 0 < A.det := by
  let B : ℝ → Matrix I I ℝ := fun t => (1-t) • A + t • (1 : Matrix I I ℝ)
  have hc : Continuous B := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  by_contra! hA
  have h0 : (B 0).det ≤ 0 := by simpa [B] using hA
  have h1 : 0 ≤ (B 1).det := by simp [B]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.matrix_det.continuousOn (show (0 : ℝ) ∈ Set.Icc (B 0).det (B 1).det from ⟨h0,h1⟩)
  rcases ht.2.eq_or_lt with heq|hlt
  · subst t; simp [B] at he
  have hp : 0 < 1-t := sub_pos.mpr hlt
  have heq : B t = (1-t) • (A - (-t / (1-t)) • (1 : Matrix I I ℝ)) := by
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ hp.ne',neg_smul,sub_neg_eq_add]
  change (B t).det = 0 at he
  rw [heq,det_smul] at he
  exact (mul_ne_zero (pow_ne_zero _ hp.ne')
    (stable_det_shift h _ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) hp.le))) he
end

/-! ## Application to the unit-conductance graph -/
section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {p q i a b : I} {x z : V I} {k : ℕ} {f g : Fn I}


open Matrix

/-- Canonical graph equation. For each occupied coordinate a, the incident
cell has base z - e_a and one neighbor for each b ≠ a. The b = a term
vanishes. This is the unnormalized unit-conductance equation. -/
def GraphHarmonic (k : ℕ) (f : Fn I) : Prop :=
  ∀ z, mass z = k → (∀ p, z ≠ corner k p) →
    ∑ a : I, (if z a = 0 then (0 : ℝ) else
      ∑ b : I, (f z - f (inc (fun i => z i - if i = a then 1 else 0) b))) = 0

lemma graph_iff : GraphHarmonic k f ↔ Harmonic k f := by
  have E (z : V I) (a : I) :
      (if z a = 0 then (0 : ℝ) else
       ∑ b : I, (f z - f (inc (fun i => z i - if i = a then 1 else 0) b))) =
      ∑ b : I, (f z - f (move z a b)) := by
    by_cases h : z a = 0
    · simp [h, move_empty h]
    · simp [h, move_dec h]
  have iff' (z : V I) :
      (∑ a : I, ∑ b : I, (f z - f (move z a b))) = 0 ↔ f z = walk f z := by
    have H : (avg fun a : I => avg fun b : I => f z - f (move z a b)) =
        f z - walk f z := by simp only [avg_sub,avg_const,walk]
    rw [← (show f z - walk f z = 0 ↔ f z = walk f z from sub_eq_zero), ← H]
    simp only [avg, ← sum_div,div_eq_zero_iff, (cardPos (I := I)).ne',or_false]
  simp only [GraphHarmonic,Harmonic,E,iff']

def extension (k : ℕ) (x : V I) : Matrix I I ℝ :=
  Matrix.of fun i j => extend k (unit j) (inc x i)

theorem extension_apply (hx : mass x + 1 = k) (hf : Harmonic k f) (i : I) :
    (extension k x *ᵥ (fun j => f (corner k j))) i = f (inc x i) := by
  let F : I → Fn I := fun j y => f (corner k j) * extend k (unit j) y
  have hb (j : I) : (∑ r, F r (corner k j)) = f (corner k j) := by
    simp [F,extend_bd (show 0 < k by omega),unit,mul_ite]
  have h := unique (harmonic_sum F (fun j => (extend_harmonic _ _).mul _))
    hf hb (z := inc x i) (by rwa [mass_inc])
  simpa only [extension,Matrix.of_apply,mulVec,dotProduct,F,mul_comm] using h

theorem extension_one (hx : mass x + 1 = k) (i : I) : ∑ j, extension k x i j = 1 := by
  simpa [mulVec,dotProduct] using extension_apply hx (harmonic_const k 1) i

lemma contrast_dipole (hx : mass x + 1 = k) (p q i : I) :
    contrast (extension k x) p q i = D (dipole k p q) x i := by
  have H (j : I) : extension k x j p - extension k x j q = dipole k p q (inc x j) :=
    unique ((extend_harmonic k (unit p)).sub (extend_harmonic k (unit q)))
      (dipole_harmonic k p q) (fun u => by simp only [extend_bd (show 0 < k by omega),
        dipole_bd (show 0 < k by omega)]) (by rwa [mass_inc])
  simp only [contrast,H,D]

lemma D_dipole (x : V I) (k : ℕ) (p q i : I) :
    D (dipole k p q) x i = (potential p q (corner k p))⁻¹ * D (potential p q) x i := by
  simp only [D,dipole,avg_mul,mul_sub]

theorem cell_mean (hk : 0 < k) (hpq : p ≠ q) (hx : x q ≤ x p) (hi : i ≠ p) :
    D (dipole k p q) x i ≤ 0 ∧
    (D (dipole k p q) x i < 0 ↔ i = q ∨ x q < x p) := by
  rw [D_dipole]
  have hpos := inv_pos.mpr (potential_pos hpq hk)
  have hn := potential_D hpq hx hi 0
  have hh : D (potential p q) x i ≤ 0 := by simpa [accum,D,avg_const] using hn
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le hh, ?_, fun h =>
    mul_neg_of_pos_of_neg hpos (potential_strict hpq hx hi h)⟩
  intro h
  by_contra! h'
  have he := le_antisymm h'.2 hx
  have e : inc x i p = inc x i q := by simp [inc,hi.symm, Ne.symm h'.1,he]
  have hd : D (potential p q) x i = 0 := by
    rw [D,(potential_odd hpq).zero e,(potential_odd hpq).mean_zero he,sub_zero]
  simp [hd] at h

theorem extension_stable (hx : mass x + 1 = k) : ∃ q, StableColumns (extension k x) q := by
  obtain ⟨q,_,hmin⟩ := exists_min_image univ x univ_nonempty
  refine ⟨q,extension_one hx,?_⟩
  intro p hpq
  have H := hmin p (mem_univ _)
  have hk : 0 < k := by omega
  simp only [contrast_dipole hx]
  exact ⟨fun i hi => (cell_mean hk hpq H hi).1,
    (cell_mean hk hpq H hpq.symm).2.mpr (Or.inl rfl)⟩
end

/-! ## Theorems for individual cells and arbitrary words -/
section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {p q i a b : I} {x z : V I} {k : ℕ} {f g : Fn I}


open Matrix

/-- All complex eigenvalues of each first-level extension have positive
real part. The ordering identifies corner i with vertex x + e_i. -/
theorem eigenvalue_pos (hx : mass x + 1 = k) {μ : ℂ}
    (he : Module.End.HasEigenvalue (complexify (extension k x)).toLin' μ) :
    0 < μ.re := by
  obtain ⟨_,h⟩ := extension_stable hx
  exact stable_eigenvalue h he

theorem determinant_pos (hx : mass x + 1 = k) : 0 < (extension k x).det := by
  obtain ⟨_,h⟩ := extension_stable hx
  exact stable_det h

theorem extension_bijective (hx : mass x + 1 = k) :
    Function.Bijective (extension k x).mulVec := by
  have hh : Function.Injective (extension k x).mulVec := by
    intro u v he
    by_contra hn
    have e : extension k x *ᵥ (u - v) = 0 := by rw [mulVec_sub,he,sub_self]
    exact (determinant_pos hx).ne' (Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨u - v,sub_ne_zero.mpr hn,e⟩)
  exact ⟨hh, LinearMap.injective_iff_surjective (f := (extension k x).toLin') |>.mp hh⟩

theorem constant_on_cell (hx : mass x + 1 = k) (hf : GraphHarmonic k f)
    (c : ℝ) (hc : ∀ i, f (inc x i) = c) : ∀ z, mass z = k → f z = c := by
  have h := graph_iff.mp hf
  have he : (fun j => f (corner k j)) = fun _ => c := by
    apply (extension_bijective hx).1
    funext i
    exact (extension_apply hx h i).trans ((hc i).trans
      (extension_apply hx (harmonic_const (I := I) k c) i).symm)
  exact fun z hz => unique h (harmonic_const k c) (congrFun he) hz

/-- The non-degeneracy conjecture, with coordinates indexed by d+1
corners. No symmetry, positivity or solvability hypotheses on f beyond
the canonical graph Dirichlet equations are required. -/
theorem nondegeneracy (d k : ℕ) (_hd : 2 ≤ d) (_hk : 2 ≤ k)
    (x : Fin (d+1) → ℕ) (hx : (∑ j, x j) = k - 1)
    (f : (Fin (d+1) → ℕ) → ℝ) (hf : GraphHarmonic k f)
    (c : ℝ) (hc : ∀ i, f (inc x i) = c) :
    ∀ z, (∑ j, z j) = k → f z = c := by
  have h : mass x + 1 = k := by unfold mass; omega
  exact constant_on_cell h hf c hc


/-- Fully expanded non-degeneracy theorem. Its statement uses only Mathlib
notation. Each occupied a supplies exactly d neighbors, indexed by b ≠ a.
At a non-corner z the sum of neighboring values equals degree times f z. -/
theorem neighbor_sum_nondegeneracy (d k : ℕ) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (x : Fin (d+1) → ℕ) (hx : (∑ j, x j) = k - 1)
    (f : (Fin (d+1) → ℕ) → ℝ)
    (hf : ∀ z : Fin (d+1) → ℕ, (∑ j, z j) = k → (∀ j, z j < k) →
      (∑ a ∈ univ.filter (fun a => 0 < z a), ∑ b ∈ univ.erase a,
        f (fun j => (z j - if j = a then 1 else 0) + if j = b then 1 else 0)) =
      ((univ.filter (fun a => 0 < z a)).card : ℝ) * (d : ℝ) * f z)
    (c : ℝ) (hc : ∀ i, f (fun j => x j + if j = i then 1 else 0) = c) :
    ∀ z : Fin (d+1) → ℕ, (∑ j, z j) = k → f z = c := by
  apply nondegeneracy d k hd hk x hx f _ c hc
  intro z hz hn
  have hlt (j : Fin (d+1)) : z j < k := by
    refine lt_of_le_of_ne ((le_mass z j).trans_eq hz) ?_
    intro hj
    exact hn j (by rw [← hz]; exact corner_of_eq (hj.trans hz.symm))
  let N := fun (a b : Fin (d+1)) => f (fun j =>
    (z j - if j = a then 1 else 0) + if j = b then 1 else 0)
  let S := univ.filter (fun a => 0 < z a)
  have he (a : Fin (d+1)) :
      (if z a = 0 then (0 : ℝ) else ∑ b : Fin (d+1),
        (f z - f (inc (fun i => z i - if i = a then 1 else 0) b))) =
      if 0 < z a then (d : ℝ) * f z - ∑ b ∈ univ.erase a, N a b else 0 := by
    by_cases ha : z a = 0
    · simp [ha]
    rw [if_neg ha,if_pos (Nat.pos_of_ne_zero ha)]
    change ∑ b, (f z - N a b) = _
    have haa : N a a = f z := congrArg f (restore ha)
    rw [← sum_erase_add _ (fun b => f z - N a b) (mem_univ a),haa,sub_self,add_zero,
        sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ a),card_univ,
        Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul]
  have hs : (∑ a ∈ S, ∑ b ∈ univ.erase a, N a b) = (S.card : ℝ) * d * f z :=
    hf z hz hlt
  simp only [he]
  rw [← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul,hs]
  ring

/-- Composition along arbitrary words, including the empty word. -/
def along {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (k : ℕ) :
    List (V I) → Matrix I I ℝ
  | [] => 1
  | x :: xs => along k xs * extension k x

theorem word_det (w : List (V I)) (hw : ∀ x ∈ w, mass x + 1 = k) :
    0 < (along k w).det := by
  induction w with
  | nil => simp [along]
  | cons x w ih =>
    rw [along,det_mul]
    exact mul_pos (ih (fun y hy => hw _ (List.mem_cons_of_mem _ hy)))
      (determinant_pos (hw _ (List.mem_cons_self ..)))

theorem word_constant (w : List (V I)) (hw : ∀ x ∈ w, mass x + 1 = k)
    (v : I → ℝ) (c : ℝ) (hc : along k w *ᵥ v = fun _ => c) : v = fun _ => c := by
  induction w generalizing v with
  | nil => simpa [along] using hc
  | cons x w ih =>
    rw [along,← mulVec_mulVec] at hc
    have hx := hw x (List.mem_cons_self ..)
    apply (extension_bijective hx).1
    rw [ih (fun y hy => hw _ (List.mem_cons_of_mem _ hy)) _ hc]
    exact funext fun i => (extension_apply hx (harmonic_const (I := I) k c) i).symm
end

end Gasket
end

#print axioms Gasket.graph_iff
#print axioms Gasket.extend_bd
#print axioms Gasket.extend_harmonic
#print axioms Gasket.unique
#print axioms Gasket.cell_mean
#print axioms Gasket.extension_apply
#print axioms Gasket.eigenvalue_pos
#print axioms Gasket.determinant_pos
#print axioms Gasket.extension_bijective
#print axioms Gasket.nondegeneracy
#print axioms Gasket.neighbor_sum_nondegeneracy
#print axioms Gasket.word_det
#print axioms Gasket.word_constant
