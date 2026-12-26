import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Infix
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sharp local thinning for two-coloured triples

Colour the triples `x < y < z` of a finite linear order `V` with two colours. A path of a colour is
a strictly increasing sequence whose *consecutive* triples have that colour; its length is its number
of edges. Let `c v` and `d v` be the largest lengths of a positive and of a negative path through
`v`, and `B(c, d) = (c + d)! / (c! d!)`.

* `Thinning.thinning`: for all `a, b` there is a random set `R ⊆ V` all of whose positive paths have
  length at most `a` and all of whose negative paths have length at most `b`, such that for every
  vertex `v` **exactly** `Pr(v ∈ R) = B(min a (c v), min b (d v)) / B(c v, d v)`.
* `Thinning.step`: the single deletion step behind it, one random threshold for both colours.
* `Thinning.weighted`, `Thinning.localized`, `Thinning.cups_caps`, `Thinning.weighted_transversal`,
  `Thinning.transversal`: consequences.
* `Thinning.one_short`: with at most one vertex fewer than the cups–caps theorem allows, every vertex
  lies on a longest path of each colour.
* `Thinning.sharp_eq`, `Thinning.sharp`, `Thinning.extremal`: in a colouring of the largest possible
  size no probability in `thinning` can be increased while the others are kept.

Probabilities are finite sums of rational numbers; there is no measure theory.

**Outline.** Each edge gets a label for each colour (`lab`), the two labels adding up to a constant
(`lab_add`). A threshold marks the vertices of longest paths at which the labels cross it
(`MarkAt`). Every longest path is marked somewhere (`hit`), no vertex is marked in both colours
(`not_both`), and no vertex is marked too often (`card_mark`). Deleting the marked vertices of one
colour shortens the longest paths of that colour, and the bounds multiply up to the stated
probability (`Claim.reduce`). A final trimming makes them exact (`Thin.exact`). -/

namespace Thinning
open Finset

/-! ## Definitions -/

section Definitions
variable {V : Type*} [LinearOrder V]

/-- `p` is a path of colour `s` inside `R`: a strictly increasing sequence of points of `R` all of
whose **consecutive** triples have colour `s`. (Below only paths with `m + 1` vertices for some `m`
occur, so it does not matter that the empty list satisfies this condition.) -/
def IsPath (χ : V → V → V → Bool) (s : Bool) (R : Finset V) (p : List V) : Prop :=
  (∀ v ∈ p, v ∈ R) ∧ p.Pairwise (· < ·) ∧ ∀ x y z, [x, y, z] <:+: p → χ x y z = s

/-- The largest number of edges of a path of colour `s` inside `R` that passes through `v`. (A path
with `m` edges has `m + 1` vertices. For `v ∉ R` there is no such path and the value is `0`.) -/
noncomputable def len (χ : V → V → V → Bool) (s : Bool) (R : Finset V) (v : V) : ℕ :=
  sSup {m | ∃ p, IsPath χ s R p ∧ v ∈ p ∧ p.length = m + 1}

/-- The largest number of edges of a path of colour `s` inside `R`. -/
noncomputable def maxLen (χ : V → V → V → Bool) (s : Bool) (R : Finset V) : ℕ :=
  R.sup (len χ s R)

/-- The binomial coefficient `B(c, d) = (c + d)! / (c! d!)`. -/
def B (c d : ℕ) : ℕ := (c + d).choose c

end Definitions

/-! ## Paths -/

section Paths
variable {V : Type*} [LinearOrder V] {χ : V → V → V → Bool} {s : Bool} {R W : Finset V}

theorem isPath_single {x : V} : IsPath χ s R [x] ↔ x ∈ R := by
  refine ⟨fun h => h.1 x (by simp), fun h => ⟨by simpa using h, List.pairwise_singleton _ _, ?_⟩⟩
  intro a b c t
  have := t.length_le
  simp at this

theorem isPath_pair {x y : V} : IsPath χ s R [x, y] ↔ x ∈ R ∧ y ∈ R ∧ x < y := by
  constructor
  · intro h
    exact ⟨h.1 x (by simp), h.1 y (by simp), by simpa using h.2.1⟩
  · intro h
    refine ⟨by simp [h.1, h.2.1], by simpa using h.2.2, fun a b c t => ?_⟩
    have := t.length_le
    simp at this

theorem isPath_cons {x y z : V} {t : List V} : IsPath χ s R (x :: y :: z :: t) ↔
    x ∈ R ∧ x < y ∧ χ x y z = s ∧ IsPath χ s R (y :: z :: t) := by
  constructor
  · intro h
    refine ⟨h.1 x (by simp), (List.pairwise_cons.mp h.2.1).1 y (by simp),
      h.2.2 x y z ⟨[], t, by simp⟩, fun v hv => h.1 v (List.mem_cons_of_mem _ hv),
      (List.pairwise_cons.mp h.2.1).2, fun a b c u => h.2.2 a b c (List.infix_cons u)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, h4.2.1⟩, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h1
      · exact h4.1 v hv
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h2
      · exact h2.trans ((List.pairwise_cons.mp h4.2.1).1 v hv)
    · intro a b c u
      rcases List.infix_cons_iff.mp u with u | u
      · simp only [List.cons_prefix_cons] at u
        obtain ⟨rfl, rfl, rfl, _⟩ := u
        exact h3
      · exact h4.2.2 a b c u

theorem IsPath.mono (h : R ⊆ W) {p : List V} (hp : IsPath χ s R p) : IsPath χ s W p :=
  ⟨fun v hv => h (hp.1 v hv), hp.2⟩

theorem IsPath.length_le {p : List V} (h : IsPath χ s R p) : p.length ≤ #R := by
  rw [← List.toFinset_card_of_nodup (h.2.1.imp fun h => ne_of_lt h)]
  exact card_le_card fun v hv => h.1 v (List.mem_toFinset.mp hv)

/-- Two paths that share an edge can be joined there. -/
theorem glue {i j : V} {q : List V} (hq : IsPath χ s R (i :: j :: q)) :
    ∀ p : List V, IsPath χ s R (p ++ [i, j]) → IsPath χ s R (p ++ i :: j :: q)
  | [], _ => hq
  | [_], h => by
      obtain ⟨h1, h2, h3, _⟩ := isPath_cons.mp h
      exact isPath_cons.mpr ⟨h1, h2, h3, hq⟩
  | _ :: b :: [], h => by
      obtain ⟨h1, h2, h3, h4⟩ := isPath_cons.mp h
      exact isPath_cons.mpr ⟨h1, h2, h3, glue hq [b] h4⟩
  | _ :: b :: e :: t, h => by
      obtain ⟨h1, h2, h3, h4⟩ := isPath_cons.mp h
      exact isPath_cons.mpr ⟨h1, h2, h3, glue hq (b :: e :: t) h4⟩

theorem IsPath.left {i j : V} {p q : List V} (h : IsPath χ s R (p ++ i :: j :: q)) :
    IsPath χ s R (p ++ [i, j]) := by
  have e : p ++ [i, j] <:+: p ++ i :: j :: q := ⟨[], q, by simp⟩
  exact ⟨fun v hv => h.1 v (e.subset hv), h.2.1.sublist e.sublist,
    fun x y z t => h.2.2 x y z (t.trans e)⟩

theorem IsPath.right {p q : List V} (h : IsPath χ s R (p ++ q)) : IsPath χ s R q := by
  have e : q <:+: p ++ q := ⟨p, [], by simp⟩
  exact ⟨fun v hv => h.1 v (e.subset hv), h.2.1.sublist e.sublist,
    fun x y z t => h.2.2 x y z (t.trans e)⟩

theorem len_bdd (v : V) : BddAbove {m | ∃ p, IsPath χ s R p ∧ v ∈ p ∧ p.length = m + 1} :=
  ⟨#R, by rintro _ ⟨p, hp, _, e⟩; have := hp.length_le; omega⟩

/-- `len` is an upper bound: no path through `v` has more edges. -/
theorem le_len {p : List V} {v : V} {m : ℕ} (h : IsPath χ s R p) (hv : v ∈ p)
    (e : p.length = m + 1) : m ≤ len χ s R v := le_csSup (len_bdd v) ⟨p, h, hv, e⟩

/-- `len` is attained: some path through `v` has exactly this many edges. -/
theorem len_mem {v : V} (hv : v ∈ R) :
    ∃ p, IsPath χ s R p ∧ v ∈ p ∧ p.length = len χ s R v + 1 :=
  Nat.sSup_mem (s := {m | ∃ p, IsPath χ s R p ∧ v ∈ p ∧ p.length = m + 1})
    ⟨0, [v], isPath_single.mpr hv, by simp, rfl⟩ (len_bdd v)

theorem len_mono (h : R ⊆ W) (v : V) : len χ s R v ≤ len χ s W v := by
  by_cases hv : v ∈ R
  · obtain ⟨p, hp, vp, e⟩ := len_mem (χ := χ) (s := s) hv
    exact le_len (hp.mono h) vp e
  · have : {m | ∃ p, IsPath χ s R p ∧ v ∈ p ∧ p.length = m + 1} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, hp, vp, _⟩
      exact hv (hp.1 v vp)
    rw [len, this]
    simp

theorem len_le_maxLen {v : V} (hv : v ∈ R) : len χ s R v ≤ maxLen χ s R :=
  le_sup (f := len χ s R) hv

/-- `maxLen` is an upper bound for all paths; it is attained by `exists_longest`. -/
theorem IsPath.le_maxLen {p : List V} {m : ℕ} (h : IsPath χ s R p) (e : p.length = m + 1) :
    m ≤ maxLen χ s R := by
  cases p with
  | nil => simp at e
  | cons v t => exact (le_len h (by simp) e).trans (len_le_maxLen (h.1 v (by simp)))

theorem maxLen_le_iff {m : ℕ} : maxLen χ s R ≤ m ↔ ∀ v ∈ R, len χ s R v ≤ m := Finset.sup_le_iff

theorem maxLen_mono (h : R ⊆ W) : maxLen χ s R ≤ maxLen χ s W :=
  maxLen_le_iff.mpr fun v hv => (len_mono h v).trans (len_le_maxLen (h hv))

variable (χ s R) in
/-- The largest number of edges before `i j` on a path that ends with `i j`. -/
noncomputable def bef (i j : V) : ℕ :=
  sSup {m | ∃ p : List V, IsPath χ s R (p ++ [i, j]) ∧ p.length = m}

variable (χ s R) in
/-- The largest number of edges after `i j` on a path that starts with `i j`. -/
noncomputable def aft (i j : V) : ℕ :=
  sSup {m | ∃ q : List V, IsPath χ s R (i :: j :: q) ∧ q.length = m}

theorem bef_bdd (i j : V) :
    BddAbove {m | ∃ p : List V, IsPath χ s R (p ++ [i, j]) ∧ p.length = m} :=
  ⟨#R, by rintro _ ⟨p, hp, rfl⟩; have := hp.length_le; simp at this; omega⟩

theorem aft_bdd (i j : V) :
    BddAbove {m | ∃ q : List V, IsPath χ s R (i :: j :: q) ∧ q.length = m} :=
  ⟨#R, by rintro _ ⟨p, hp, rfl⟩; have := hp.length_le; simp at this; omega⟩

theorem le_bef {p : List V} {i j : V} (h : IsPath χ s R (p ++ [i, j])) :
    p.length ≤ bef χ s R i j := le_csSup (bef_bdd i j) ⟨p, h, rfl⟩

theorem le_aft {q : List V} {i j : V} (h : IsPath χ s R (i :: j :: q)) :
    q.length ≤ aft χ s R i j := le_csSup (aft_bdd i j) ⟨q, h, rfl⟩

theorem bef_mem {i j : V} (hi : i ∈ R) (hj : j ∈ R) (ij : i < j) :
    ∃ p : List V, IsPath χ s R (p ++ [i, j]) ∧ p.length = bef χ s R i j :=
  Nat.sSup_mem (s := {m | ∃ p : List V, IsPath χ s R (p ++ [i, j]) ∧ p.length = m})
    ⟨0, [], isPath_pair.mpr ⟨hi, hj, ij⟩, rfl⟩ (bef_bdd i j)

theorem aft_mem {i j : V} (hi : i ∈ R) (hj : j ∈ R) (ij : i < j) :
    ∃ q : List V, IsPath χ s R (i :: j :: q) ∧ q.length = aft χ s R i j :=
  Nat.sSup_mem (s := {m | ∃ q : List V, IsPath χ s R (i :: j :: q) ∧ q.length = m})
    ⟨0, [], isPath_pair.mpr ⟨hi, hj, ij⟩, rfl⟩ (aft_bdd i j)

/-- The best path through an edge passes through both of its ends. -/
theorem through {i j : V} (hi : i ∈ R) (hj : j ∈ R) (ij : i < j) :
    bef χ s R i j + aft χ s R i j + 1 ≤ len χ s R i ∧
    bef χ s R i j + aft χ s R i j + 1 ≤ len χ s R j := by
  obtain ⟨p, hp, ep⟩ := bef_mem (χ := χ) (s := s) hi hj ij
  obtain ⟨q, hq, eq⟩ := aft_mem (χ := χ) (s := s) hi hj ij
  have h := glue hq p hp
  exact ⟨le_len h (by simp) (by simp; omega), le_len h (by simp) (by simp; omega)⟩

/-- At a turn of colour `s` the ranks of colour `s` change strictly. -/
theorem turn {i j k : V} (hi : i ∈ R) (hj : j ∈ R) (hk : k ∈ R) (ij : i < j) (jk : j < k)
    (t : χ i j k = s) :
    bef χ s R i j + 1 ≤ bef χ s R j k ∧ aft χ s R j k + 1 ≤ aft χ s R i j := by
  obtain ⟨p, hp, ep⟩ := bef_mem (χ := χ) (s := s) hi hj ij
  obtain ⟨q, hq, eq⟩ := aft_mem (χ := χ) (s := s) hj hk jk
  have h0 : IsPath χ s R [i, j, k] := isPath_cons.mpr ⟨hi, ij, t, isPath_pair.mpr ⟨hj, hk, jk⟩⟩
  have h1 : IsPath χ s R ((p ++ [i]) ++ [j, k]) := by simpa using glue h0 p hp
  have h1 := le_bef h1
  have h2 := le_aft (isPath_cons.mpr ⟨hi, ij, t, hq⟩)
  simp at h1 h2
  omega

end Paths

/-! ## Labels and marks -/

section Marks
variable {V : Type*} [LinearOrder V] (χ : V → V → V → Bool) (W : Finset V)

/-- The sum of the two maximal lengths. -/
noncomputable def tot : ℕ := maxLen χ true W + maxLen χ false W

/-- The number of thresholds. -/
noncomputable def num : ℕ := tot χ W * (tot χ W).factorial

/-- The label of the edge `u v`, between `0` and `num χ W`. The labels of the two colours are
complementary, see `lab_add`. -/
noncomputable def lab (s : Bool) (u v : V) : ℚ :=
  num χ W * ((bef χ s W u v + 1 + aft χ (!s) W u v : ℕ) /
    (bef χ s W u v + aft χ s W u v + 1 + (bef χ (!s) W u v + aft χ (!s) W u v + 1) : ℕ))

/-- `u v` is the `p`-th edge of some path of colour `s` with the maximal number of edges. -/
def Full (s : Bool) (p : ℕ) (u v : V) : Prop :=
  u ∈ W ∧ v ∈ W ∧ u < v ∧ bef χ s W u v + 1 = p ∧ aft χ s W u v + p = maxLen χ s W

/-- The threshold `k` marks `v` as the vertex number `i` (counted from `0`) of a longest path of
colour `s`: the label of the edge that enters `v` is at most `k` and the label of the edge that
leaves `v` is larger than `k`. No condition is imposed where there is no edge. -/
def MarkAt (s : Bool) (k : ℕ) (v : V) (i : ℕ) : Prop :=
  i ≤ maxLen χ s W ∧ (0 < i → ∃ u, Full χ W s i u v ∧ lab χ W s u v ≤ k) ∧
    (i < maxLen χ s W → ∃ w, Full χ W s (i + 1) v w ∧ (k : ℚ) < lab χ W s v w)

variable {χ W} {s : Bool} {u v w : V}

theorem tot_eq (s : Bool) : maxLen χ s W + maxLen χ (!s) W = tot χ W := by
  cases s <;> simp [tot, add_comm]

theorem lab_add (s : Bool) (u v : V) : lab χ W s u v + lab χ W (!s) u v = num χ W := by
  simp only [lab, Bool.not_not]
  rw [← mul_add, add_comm (bef χ (!s) W u v + aft χ (!s) W u v + 1), ← add_div,
    div_eq_one_iff_eq _ |>.mpr, mul_one]
  · push_cast; ring
  · positivity

/-- `lab ≥ (bef + 1 + aft') * tot!`. -/
theorem le_lab (hu : u ∈ W) (hv : v ∈ W) (uv : u < v) (s : Bool) {m : ℕ}
    (h : m ≤ bef χ s W u v + 1 + aft χ (!s) W u v) :
    (((tot χ W).factorial * m : ℕ) : ℚ) ≤ lab χ W s u v := by
  have h1 := ((through (χ := χ) (s := s) hu hv uv).1).trans (len_le_maxLen hu)
  have h2 := ((through (χ := χ) (s := !s) hu hv uv).1).trans (len_le_maxLen hu)
  have h3 := tot_eq (χ := χ) (W := W) s
  rw [lab, mul_div_assoc', le_div_iff₀ (by positivity), num]
  norm_cast
  calc _ ≤ (tot χ W).factorial * (bef χ s W u v + 1 + aft χ (!s) W u v) * tot χ W := by
        gcongr; omega
    _ = _ := by ring

theorem Full.lab_eq {p : ℕ} (h : Full χ W s p u v) : lab χ W s u v =
    num χ W * ((p + aft χ (!s) W u v : ℕ) /
      (maxLen χ s W + (bef χ (!s) W u v + aft χ (!s) W u v + 1) : ℕ)) := by
  obtain ⟨_, _, _, h1, h2⟩ := h
  rw [lab, h1, show bef χ s W u v + aft χ s W u v + 1 = maxLen χ s W by omega]

theorem Full.lab_not_eq {p q : ℕ} (h : Full χ W s (p + 1) u v) (e : p + q = maxLen χ s W) :
    lab χ W (!s) u v = num χ W * ((q + bef χ (!s) W u v : ℕ) /
      (maxLen χ s W + (bef χ (!s) W u v + aft χ (!s) W u v + 1) : ℕ)) := by
  obtain ⟨_, _, _, h1, h2⟩ := h
  rw [lab, Bool.not_not, show bef χ (!s) W u v + 1 + aft χ s W u v = q + bef χ (!s) W u v by omega,
    add_comm (bef χ (!s) W u v + aft χ (!s) W u v + 1),
    show bef χ s W u v + aft χ s W u v + 1 = maxLen χ s W by omega]

/-! ### Three small inequalities -/

theorem arith_low {D U d a X : ℕ} (i : ℕ) (hX : 0 < X) (h : X ≤ U + d) :
    ((D * i : ℕ) : ℚ) ≤ (D * (U + d) : ℕ) * ((i + a : ℕ) / (X : ℕ)) := by
  rw [mul_div_assoc', le_div_iff₀ (by exact_mod_cast hX)]
  norm_cast
  calc D * i * X ≤ D * (i + a) * (U + d) := by gcongr; omega
    _ = _ := by ring

theorem arith_mono {U i a b a' b' : ℕ} (hi : i ≤ U) (ha : a' + 1 ≤ a) (hb : b + 1 ≤ b') :
    ((i + 1 + a' : ℕ) : ℚ) / (U + (b' + a' + 1) : ℕ) ≤ (i + a : ℕ) / (U + (b + a + 1) : ℕ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hi
  calc _ ≤ (i + 1 + a') * (i + z + (b + (a' + 1 + x) + 1)) +
        ((i + a' + 1) * y + x * (z + b + 1 + y)) := Nat.le_add_right _ _
    _ = _ := by ring

/-- Labels of an edge entering `v` in place `j` and an edge leaving `v` in place `i < j`. -/
theorem separation {D i j : ℕ} (hD : D * (maxLen χ s W + len χ (!s) W v) = num χ W) (ij : i < j)
    (he : Full χ W s j u v) (hf : Full χ W s (i + 1) v w) :
    ((D * j : ℕ) : ℚ) + lab χ W s v w ≤ lab χ W s u v + (D * i : ℕ) := by
  have t : χ u v w = !s := by
    by_contra t
    have t : χ u v w = s := by revert t; cases χ u v w <;> cases s <;> simp
    have := (turn he.1 he.2.1 hf.2.1 he.2.2.1 hf.2.2.1 t).1
    have := he.2.2.2.1
    have := hf.2.2.2.1
    omega
  have t := turn he.1 he.2.1 hf.2.1 he.2.2.1 hf.2.2.1 t
  have hd := (through (χ := χ) (s := !s) he.1 he.2.1 he.2.2.1).2
  have hi : i ≤ maxLen χ s W := by have := hf.2.2.2.2; omega
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ij.le
  rw [he.lab_eq, hf.lab_eq, ← hD]
  have h1 := arith_low (D := D) (U := maxLen χ s W) (d := len χ (!s) W v) (a := 0) x
    (X := maxLen χ s W + (bef χ (!s) W u v + aft χ (!s) W u v + 1)) (by omega) (by omega)
  have h2 := mul_le_mul_of_nonneg_left (arith_mono (U := maxLen χ s W) hi t.2 t.1)
    (show (0 : ℚ) ≤ (D * (maxLen χ s W + len χ (!s) W v) : ℕ) by positivity)
  have h3 : ((i + x + aft χ (!s) W u v : ℕ) : ℚ) /
      (maxLen χ s W + (bef χ (!s) W u v + aft χ (!s) W u v + 1) : ℕ) =
      (x + 0 : ℕ) / (maxLen χ s W + (bef χ (!s) W u v + aft χ (!s) W u v + 1) : ℕ) +
      (i + aft χ (!s) W u v : ℕ) /
        (maxLen χ s W + (bef χ (!s) W u v + aft χ (!s) W u v + 1) : ℕ) := by
    rw [← add_div]; push_cast; ring
  have h4 : ((D * (i + x) : ℕ) : ℚ) = (D * i : ℕ) + (D * x : ℕ) := by push_cast; ring
  rw [h3, h4]
  generalize ((D * (maxLen χ s W + len χ (!s) W v) : ℕ) : ℚ) = N at h1 h2 ⊢
  rw [mul_add]
  linarith

theorem margin_enter {D i : ℕ} (hD : D * (maxLen χ s W + len χ (!s) W v) = num χ W)
    (he : Full χ W s i u v) : ((D * i : ℕ) : ℚ) ≤ lab χ W s u v := by
  rw [he.lab_eq, ← hD]
  have := (through (χ := χ) (s := !s) he.1 he.2.1 he.2.2.1).2
  exact arith_low i (by omega) (by omega)

theorem margin_leave {D i q : ℕ} (hD : D * (maxLen χ s W + len χ (!s) W v) = num χ W)
    (e : i + q = maxLen χ s W) (hf : Full χ W s (i + 1) v w) :
    lab χ W s v w + (D * q : ℕ) ≤ num χ W := by
  have h := (through (χ := χ) (s := !s) hf.1 hf.2.1 hf.2.2.1).1
  rw [← lab_add s v w, hf.lab_not_eq e, ← hD]
  gcongr
  exact arith_low q (by omega) (by omega)

/-! ### Every longest path is marked -/

theorem full_of_path {l r : List V} (h : IsPath χ s W (l ++ u :: v :: r))
    (e : l.length + r.length + 1 = maxLen χ s W) : Full χ W s (l.length + 1) u v := by
  have hu : u ∈ W := h.1 u (by simp)
  have hv : v ∈ W := h.1 v (by simp)
  have uv : u < v := by simpa using h.right.2.1.sublist (l₁ := [u, v]) (by simp)
  have h1 := le_bef h.left
  have h2 := le_aft h.right
  have h3 := ((through (χ := χ) (s := s) hu hv uv).1).trans (len_le_maxLen hu)
  exact ⟨hu, hv, uv, by omega, by omega⟩

theorem hit_aux (k : ℕ) : ∀ (r l : List V) (v : V), IsPath χ s W (l ++ v :: r) →
    l.length + r.length = maxLen χ s W →
    (0 < l.length → ∃ u, Full χ W s l.length u v ∧ lab χ W s u v ≤ k) →
    ∃ x ∈ v :: r, ∃ i, MarkAt χ W s k x i
  | [], l, v, _, e, h => by
      simp only [List.length_nil, add_zero] at e
      exact ⟨v, by simp, l.length, e.le, h, fun t => absurd t (by omega)⟩
  | w :: r, l, v, hp, e, h => by
      simp only [List.length_cons] at e
      have f := full_of_path hp (by omega)
      by_cases t : (k : ℚ) < lab χ W s v w
      · exact ⟨v, by simp, l.length, by omega, h, fun _ => ⟨w, f, t⟩⟩
      · obtain ⟨x, hx, i, hi⟩ := hit_aux k r (l ++ [v]) w (by simpa using hp) (by simp; omega)
          (fun _ => ⟨v, by simpa using f, not_lt.mp t⟩)
        exact ⟨x, List.mem_cons_of_mem _ hx, i, hi⟩

theorem hit (k : ℕ) {p : List V} (hp : IsPath χ s W p) (e : p.length = maxLen χ s W + 1) :
    ∃ v ∈ p, ∃ i, MarkAt χ W s k v i := by
  cases p with
  | nil => simp at e
  | cons v r => exact hit_aux k r [] v hp (by simpa using e) (fun h => absurd h (by simp))

/-! ### A vertex is not marked in both colours -/

theorem MarkAt.low {k k' i h g : ℕ} (hk : k + k' + 1 = num χ W) (hi : MarkAt χ W s k v i)
    (hh : MarkAt χ W (!s) k' v h) (e : h + g = maxLen χ (!s) W) :
    (tot χ W).factorial * (i + g) ≤ k := by
  have enter : 0 < i → ∃ u, Full χ W s i u v ∧ lab χ W s u v ≤ k := hi.2.1
  have leave : 0 < g → ∃ w, Full χ W (!s) (h + 1) v w ∧ lab χ W s v w < (k + 1 : ℕ) := by
    intro hg
    obtain ⟨w, f, t⟩ := hh.2.2 (by omega)
    refine ⟨w, f, ?_⟩
    have := lab_add (χ := χ) (W := W) s v w
    have hk : (k : ℚ) + k' + 1 = num χ W := by exact_mod_cast hk
    push_cast
    linarith
  rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos g with rfl | hg0
  · simp
  · obtain ⟨w, f, t⟩ := leave hg0
    have a := f.2.2.2
    have := (le_lab (m := 0 + g) f.1 f.2.1 f.2.2.1 s (by omega)).trans_lt t
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · obtain ⟨u, f, t⟩ := enter hi0
    have a := f.2.2.2
    exact_mod_cast (le_lab (m := i + 0) f.1 f.2.1 f.2.2.1 s (by omega)).trans t
  · obtain ⟨w, f, t⟩ := leave hg0
    obtain ⟨u, f', t'⟩ := enter hi0
    have a := f.2.2.2
    have a' := f'.2.2.2
    rcases (Bool.eq_or_eq_not (χ u v w) s) with c | c
    · have := (turn f'.1 f'.2.1 f.2.1 f'.2.2.1 f.2.2.1 c).1
      have := (le_lab (m := i + g) f.1 f.2.1 f.2.2.1 s (by omega)).trans_lt t
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    · have := (turn f'.1 f'.2.1 f.2.1 f'.2.2.1 f.2.2.1 c).2
      exact_mod_cast (le_lab (m := i + g) f'.1 f'.2.1 f'.2.2.1 s (by omega)).trans t'

theorem not_both {k k' i h : ℕ} (hk : k + k' + 1 = num χ W) (hi : MarkAt χ W s k v i)
    (hh : MarkAt χ W (!s) k' v h) : False := by
  obtain ⟨g, eg⟩ := Nat.exists_eq_add_of_le hh.1
  obtain ⟨j, ej⟩ := Nat.exists_eq_add_of_le hi.1
  have h1 := hi.low hk hh eg.symm
  have h2 := hh.low (s := !s) (k' := k) (g := j) (by omega) (by simpa using hi)
    (by simpa using ej.symm)
  have h3 : (tot χ W).factorial * (i + g) + (tot χ W).factorial * (h + j) = num χ W := by
    rw [num, ← tot_eq s, eg, ej]; ring
  omega

/-! ### A vertex is not marked too often -/

theorem MarkAt.len_eq {k i : ℕ} (h : MarkAt χ W s k v i) (hv : v ∈ W) (pos : 0 < maxLen χ s W) :
    len χ s W v = maxLen χ s W := by
  refine le_antisymm (len_le_maxLen hv) ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨w, f, _⟩ := h.2.2 pos
    have := (through (χ := χ) (s := s) f.1 f.2.1 f.2.2.1).1
    have := f.2.2.2
    omega
  · obtain ⟨u, f, _⟩ := h.2.1 hi
    have := (through (χ := χ) (s := s) f.1 f.2.1 f.2.2.1).2
    have := f.2.2.2
    omega

theorem role_unique {D k k' i i' m : ℕ} (hD : D * (maxLen χ s W + len χ (!s) W v) = num χ W)
    (h : MarkAt χ W s k v i) (h' : MarkAt χ W s k' v i') (e : m + D * i = k)
    (e' : m + D * i' = k') : ¬ i < i' := by
  intro lt
  obtain ⟨w, f, t⟩ := h.2.2 (lt.trans_le h'.1)
  obtain ⟨u, f', t'⟩ := h'.2.1 (Nat.zero_lt_of_lt lt)
  have := separation hD lt f' f
  have e : (m : ℚ) + (D * i : ℕ) = k := by exact_mod_cast e
  have e' : (m : ℚ) + (D * i' : ℕ) = k' := by exact_mod_cast e'
  linarith

open Classical in
/-- `v` is marked by at most the fraction `d / (U + d)` of all thresholds. Subtract `D * i` from a
threshold that marks `v` as vertex number `i`: this is injective by `separation`, and the margins
show that the result is less than `D * d`. -/
theorem card_mark (pos : 0 < maxLen χ s W) (hv : v ∈ W) :
    #{k ∈ range (num χ W) | ∃ i, MarkAt χ W s k v i} * (maxLen χ s W + len χ (!s) W v) ≤
      num χ W * len χ (!s) W v := by
  obtain ⟨D, hD⟩ : ∃ D, D * (maxLen χ s W + len χ (!s) W v) = num χ W := by
    have h1 := len_le_maxLen (χ := χ) (s := !s) hv
    have h2 := tot_eq (χ := χ) (W := W) s
    obtain ⟨D, hD⟩ := Dvd.dvd.mul_left (Nat.dvd_factorial
      (show 0 < maxLen χ s W + len χ (!s) W v by omega) (by omega : _ ≤ tot χ W)) (tot χ W)
    exact ⟨D, by rw [num, hD, mul_comm]⟩
  have : #{k ∈ range (num χ W) | ∃ i, MarkAt χ W s k v i} ≤ #(range (D * len χ (!s) W v)) := by
    have key : ∀ k ∈ ({k ∈ range (num χ W) | ∃ i, MarkAt χ W s k v i} : Finset ℕ),
        ∃ m ∈ range (D * len χ (!s) W v), ∃ i, MarkAt χ W s k v i ∧ m + D * i = k := by
      intro k hk
      obtain ⟨hk, i, hi⟩ := mem_filter.mp hk
      rw [mem_range] at hk
      have low : D * i ≤ k := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · simp
        · obtain ⟨u, f, t⟩ := hi.2.1 h0
          exact_mod_cast (margin_enter hD f).trans t
      have high : k < D * i + D * len χ (!s) W v := by
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hi.1
        rw [hq] at hD
        have hD' : D * i + D * len χ (!s) W v + D * q = num χ W := by rw [← hD]; ring
        rcases Nat.eq_zero_or_pos q with rfl | h0
        · omega
        · obtain ⟨w, f, t⟩ := hi.2.2 (by omega)
          have := margin_leave (hq ▸ hD) hq.symm f
          have : ((k + D * q : ℕ) : ℚ) < (num χ W : ℕ) := by push_cast at this ⊢; linarith
          have : k + D * q < num χ W := by exact_mod_cast this
          omega
      exact ⟨k - D * i, mem_range.mpr (by omega), i, hi, by omega⟩
    choose! f hf hf' using key
    refine card_le_card_of_injOn f hf ?_
    intro k hk k' hk' ff
    obtain ⟨i, hi, e⟩ := hf' k hk
    obtain ⟨i', hi', e'⟩ := hf' k' hk'
    rw [← ff] at e'
    have h1 := role_unique hD hi hi' e e'
    have h2 := role_unique hD hi' hi e' e
    obtain rfl : i = i' := by omega
    omega
  rw [card_range] at this
  calc _ ≤ D * len χ (!s) W v * (maxLen χ s W + len χ (!s) W v) := by gcongr
    _ = _ := by rw [← hD]; ring

end Marks

/-! ## One step -/

section Step
variable {V : Type*} [LinearOrder V] {χ : V → V → V → Bool} {W : Finset V} {s : Bool}

theorem maxLen_lt (h : W.Nonempty) : maxLen χ s W < #W := by
  obtain ⟨v, hv, e⟩ := exists_mem_eq_sup W h (len χ s W)
  obtain ⟨p, hp, _, e'⟩ := len_mem (χ := χ) (s := s) hv
  have := hp.length_le
  rw [maxLen, e]
  omega

theorem maxLen_pos (hW : 2 ≤ #W) (s : Bool) : 0 < maxLen χ s W := by
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp hW
  rcases lt_or_gt_of_ne ab with h | h
  · exact (isPath_pair.mpr ⟨ha, hb, h⟩).le_maxLen (m := 1) rfl
  · exact (isPath_pair.mpr ⟨hb, ha, h⟩).le_maxLen (m := 1) rfl

/-- Longest paths exist. -/
theorem exists_longest (h : W.Nonempty) : ∃ p, IsPath χ s W p ∧ p.length = maxLen χ s W + 1 := by
  obtain ⟨v, hv, e⟩ := exists_mem_eq_sup W h (len χ s W)
  obtain ⟨p, hp, _, e'⟩ := len_mem (χ := χ) (s := s) hv
  exact ⟨p, hp, by rw [e', maxLen, e]⟩

variable (χ W) in
open Classical in
/-- The vertices marked by the threshold `k`. For the second colour the thresholds are read in the
reverse order, because the labels of the two colours are complementary. -/
noncomputable def marked (s : Bool) (k : ℕ) : Finset V :=
  {v ∈ W | ∃ i, MarkAt χ W s (if s then k else num χ W - 1 - k) v i}

open Classical in
theorem card_marked (v : V) (hv : v ∈ W) (s : Bool) :
    #{k : Fin (num χ W) | v ∈ marked χ W s k} =
      #{k ∈ range (num χ W) | ∃ i, MarkAt χ W s k v i} := by
  rw [card_filter, card_filter, ← Finset.sum_range (fun k => if v ∈ marked χ W s k then 1 else 0)]
  cases s
  · rw [← Finset.sum_range_reflect (fun k => if ∃ i, MarkAt χ W false k v i then 1 else 0)]
    exact sum_congr rfl fun k _ => by simp [marked, hv]
  · exact sum_congr rfl fun k _ => by simp [marked, hv]

variable (χ) in
/-- `step` for a subset `W` and with a variable colour. -/
theorem step_on (hW : 2 ≤ #W) : ∃ (N : ℕ) (P : Bool → Fin N → Finset V), 0 < N ∧
    (∀ k, Disjoint (P true k) (P false k)) ∧
    (∀ s k p, IsPath χ s W p → p.length = maxLen χ s W + 1 → ∃ v ∈ p, v ∈ P s k) ∧
    ∀ s, ∀ v ∈ W, (#{k | v ∈ P s k} : ℚ) / N ≤ if len χ s W v = maxLen χ s W then
      (len χ (!s) W v : ℚ) / (maxLen χ s W + len χ (!s) W v) else 0 := by
  classical
  have pos := fun s => maxLen_pos (χ := χ) hW s
  have hN : 0 < num χ W := Nat.mul_pos (Nat.add_pos_left (pos true) _) (Nat.factorial_pos _)
  refine ⟨num χ W, fun s k => marked χ W s k, hN, ?_, ?_, ?_⟩
  · intro k
    refine disjoint_left.mpr fun v h1 h2 => ?_
    obtain ⟨_, i, hi⟩ := mem_filter.mp h1
    obtain ⟨_, h, hh⟩ := mem_filter.mp h2
    exact not_both (s := true) (by have := k.2; simp; omega) hi hh
  · intro s k p hp e
    obtain ⟨v, hv, h⟩ := hit (if s then k else num χ W - 1 - k) hp e
    exact ⟨v, hv, mem_filter.mpr ⟨hp.1 v hv, h⟩⟩
  · intro s v hv
    rw [card_marked v hv s]
    split_ifs with h
    · have := card_mark (pos s) hv
      have := pos s
      rw [div_le_div_iff₀ (by exact_mod_cast hN) (by positivity)]
      norm_cast
      rwa [mul_comm (len χ (!s) W v)]
    · rw [filter_false_of_mem]
      · simp
      · rintro k _ ⟨i, hi⟩
        exact h (hi.len_eq hv (pos s))

end Step

/-! ## The factor -/

section Factor

theorem B_pos (c d : ℕ) : 0 < B c d := Nat.choose_pos (Nat.le_add_right _ _)

theorem B_comm (c d : ℕ) : B c d = B d c := by
  rw [B, B, Nat.choose_symm_add, add_comm]

theorem B_succ (c d : ℕ) : (c + 1) * B (c + 1) d = (c + 1 + d) * B c d := by
  have := Nat.add_one_mul_choose_eq (c + d) c
  rw [B, B, show c + 1 + d = (c + d).succ by omega, mul_comm]
  exact this.symm

theorem B_mono {c c' d d' : ℕ} (hc : c ≤ c') (hd : d ≤ d') : B c d ≤ B c' d' := by
  calc B c d ≤ B c d' := Nat.choose_le_choose _ (by omega)
    _ = B d' c := B_comm _ _
    _ ≤ B d' c' := Nat.choose_le_choose _ (by omega)
    _ = B c' d' := B_comm _ _

/-- The factor of the thinning theorem. -/
def F (a b c d : ℕ) : ℚ := (B (min a c) (min b d) : ℚ) / B c d

theorem F_nonneg (a b c d : ℕ) : 0 ≤ F a b c d := by unfold F; positivity

theorem F_comm (a b c d : ℕ) : F a b c d = F b a d c := by
  rw [F, F, B_comm c d, B_comm (min a c)]

theorem F_self {a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) : F a b c d = 1 := by
  rw [F, min_eq_right hc, min_eq_right hd, div_self]
  exact_mod_cast (B_pos c d).ne'

theorem F_succ_le (a b c d : ℕ) : F a b (c + 1) d ≤ F a b c d := by
  have h1 := B_pos c d
  have h2 := B_pos (c + 1) d
  rw [F, F, div_le_div_iff₀ (by exact_mod_cast h2) (by exact_mod_cast h1)]
  norm_cast
  rcases Nat.lt_or_ge c a with h | h
  · rw [min_eq_right h, min_eq_right h.le]
    have e1 := B_succ c d
    have e2 := B_succ c (min b d)
    refine Nat.le_of_mul_le_mul_left (c := c + 1) ?_ (Nat.succ_pos c)
    calc (c + 1) * (B (c + 1) (min b d) * B c d)
        = (c + 1 + min b d) * B c (min b d) * B c d := by rw [← e2]; ring
      _ ≤ (c + 1 + d) * B c (min b d) * B c d := by gcongr; exact min_le_right _ _
      _ = B c (min b d) * ((c + 1 + d) * B c d) := by ring
      _ = _ := by rw [← e1]; ring
  · rw [min_eq_left h, min_eq_left (h.trans (Nat.le_succ c))]
    exact Nat.mul_le_mul_left _ (B_mono (Nat.le_succ c) le_rfl)

theorem F_anti_left (a b d : ℕ) {c c' : ℕ} (h : c ≤ c') : F a b c' d ≤ F a b c d :=
  antitone_nat_of_succ_le (f := fun c => F a b c d) (fun c => F_succ_le a b c d) h

theorem F_anti (a b : ℕ) {c c' d d' : ℕ} (hc : c ≤ c') (hd : d ≤ d') :
    F a b c' d' ≤ F a b c d := by
  refine (F_anti_left a b d' hc).trans ?_
  rw [F_comm a b c d', F_comm a b c d]
  exact F_anti_left b a c hd

theorem F_step {a u : ℕ} (b d : ℕ) (h : a ≤ u) :
    F a b (u + 1) d = ((u + 1 : ℕ) : ℚ) / ((u + 1 : ℕ) + d) * F a b u d := by
  have h1 : (B u d : ℚ) ≠ 0 := by exact_mod_cast (B_pos u d).ne'
  have h2 : (B (u + 1) d : ℚ) ≠ 0 := by exact_mod_cast (B_pos (u + 1) d).ne'
  have h3 : ((u + 1 : ℕ) : ℚ) * B (u + 1) d = ((u + 1 : ℕ) + d) * B u d := by
    exact_mod_cast B_succ u d
  have h4 : (((u + 1 : ℕ) : ℚ) + d) ≠ 0 := by positivity
  rw [F, F, min_eq_left h, min_eq_left (h.trans (Nat.le_succ u)), div_mul_div_comm,
    div_eq_div_iff h2 (mul_ne_zero h4 h1), ← h3]
  ring

end Factor

/-! ## Random subsets -/

section Random
variable {V : Type*} [LinearOrder V] [Fintype V] {good : Finset V → Prop} {f g : V → ℚ}

/-- Some random set is always good and contains each `v` with probability at least `f v`. -/
def Thin (good : Finset V → Prop) (f : V → ℚ) : Prop :=
  ∃ mu : Finset V → ℚ, (∀ R, 0 ≤ mu R) ∧ ∑ R, mu R = 1 ∧ (∀ R, mu R ≠ 0 → good R) ∧
    ∀ v, f v ≤ ∑ R with v ∈ R, mu R

theorem Thin.mono (h : Thin good f) (hg : ∀ v, g v ≤ f v) : Thin good g := by
  obtain ⟨mu, h1, h2, h3, h4⟩ := h
  exact ⟨mu, h1, h2, h3, fun v => (hg v).trans (h4 v)⟩

/-- Choose one of `N` random sets uniformly. -/
theorem Thin.mix {N : ℕ} (hN : 0 < N) {f : Fin N → V → ℚ} (h : ∀ k, Thin good (f k)) :
    Thin good fun v => (∑ k, f k v) / N := by
  choose mu h1 h2 h3 h4 using h
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨fun R => (∑ k, mu k R) / N, fun R => ?_, ?_, fun R hR => ?_, fun v => ?_⟩
  · exact div_nonneg (sum_nonneg fun k _ => h1 k R) (Nat.cast_nonneg N)
  · rw [← sum_div, sum_comm, sum_congr rfl fun k _ => h2 k]
    simp [hN']
  · have t : ∑ k, mu k R ≠ 0 := fun t => hR (by simp [t])
    obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero t
    exact h3 k R hk
  · rw [← sum_div, sum_comm]
    exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => h4 k v) (Nat.cast_nonneg N)

/-- The constant random set. -/
theorem Thin.const {W : Finset V} (h : good W) : Thin good fun v => if v ∈ W then 1 else 0 := by
  refine ⟨fun R => if R = W then 1 else 0, fun R => ?_, ?_, fun R hR => ?_, fun v => ?_⟩
  · positivity
  · simp
  · obtain rfl : R = W := by by_contra t; simp [t] at hR
    exact h
  · rw [sum_ite_eq' _ W]; simp

/-- Trimming: if good sets are closed under subsets, all probabilities can be made exact. One vertex
after the other is removed with the right conditional probability. -/
theorem Thin.exact (down : ∀ R R', R' ⊆ R → good R → good R') (h : Thin good f)
    (hf : ∀ v, 0 ≤ f v) :
    ∃ mu : Finset V → ℚ, (∀ R, 0 ≤ mu R) ∧ ∑ R, mu R = 1 ∧ (∀ R, mu R ≠ 0 → good R) ∧
      ∀ v, ∑ R with v ∈ R, mu R = f v := by
  have key : ∀ T : Finset V, ∃ mu : Finset V → ℚ, (∀ R, 0 ≤ mu R) ∧ ∑ R, mu R = 1 ∧
      (∀ R, mu R ≠ 0 → good R) ∧ (∀ v, f v ≤ ∑ R with v ∈ R, mu R) ∧
      ∀ v ∈ T, ∑ R with v ∈ R, mu R = f v := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨mu, h1, h2, h3, h4⟩ := h
      exact ⟨mu, h1, h2, h3, h4, by simp⟩
    | insert x T _ ih =>
      obtain ⟨mu, h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨q, q0, q1, hq⟩ : ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ q * ∑ R with x ∈ R, mu R = f x := by
        rcases (hf x).eq_or_lt with t | t
        · exact ⟨0, le_rfl, zero_le_one, by rw [← t, zero_mul]⟩
        · have m := t.trans_le (h4 x)
          exact ⟨f x / ∑ R with x ∈ R, mu R, (div_pos t m).le, (div_le_one m).mpr (h4 x),
            div_mul_cancel₀ _ m.ne'⟩
      let mu' : Finset V → ℚ := fun R' =>
        ∑ R, mu R * (q * (if R = R' then 1 else 0) + (1 - q) * (if R.erase x = R' then 1 else 0))
      have ex : ∀ g : Finset V → ℚ,
          ∑ R', mu' R' * g R' = ∑ R, mu R * (q * g R + (1 - q) * g (R.erase x)) := by
        intro g
        simp only [mu', sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun R _ => ?_
        simp only [mul_assoc, add_mul, ← mul_sum, sum_add_distrib, ite_mul, one_mul, zero_mul,
          sum_ite_eq, mem_univ, ite_true]
      have marg : ∀ (nu : Finset V → ℚ) v,
          ∑ R with v ∈ R, nu R = ∑ R, nu R * (if v ∈ R then 1 else 0) := by
        intro nu v; rw [sum_filter]; exact sum_congr rfl fun R _ => by simp
      have same : ∀ v, v ≠ x → ∑ R with v ∈ R, mu' R = ∑ R with v ∈ R, mu R := by
        intro v hv
        rw [marg, marg, ex]
        refine sum_congr rfl fun R _ => ?_
        simp only [mem_erase, ne_eq, hv, not_false_eq_true, true_and]
        ring
      have new : ∑ R with x ∈ R, mu' R = f x := by
        rw [← hq, marg, marg, ex, mul_sum]
        refine sum_congr rfl fun R _ => ?_
        simp only [notMem_erase, ite_false]
        ring
      refine ⟨mu', fun R' => ?_, ?_, fun R' hR => ?_, fun v => ?_, fun v hv => ?_⟩
      · refine sum_nonneg fun R _ => mul_nonneg (h1 R) (add_nonneg (mul_nonneg q0 ?_)
          (mul_nonneg (sub_nonneg.mpr q1) ?_)) <;> split_ifs <;> norm_num
      · have := ex fun _ => 1
        simpa [h2] using this
      · obtain ⟨R, _, hR⟩ := exists_ne_zero_of_sum_ne_zero hR
        have g := h3 R (left_ne_zero_of_mul hR)
        by_cases a : R = R'
        · exact a ▸ g
        · by_cases b : R.erase x = R'
          · exact b ▸ down _ _ (erase_subset _ _) g
          · simp [a, b] at hR
      · by_cases t : v = x
        · rw [t, new]
        · rw [same v t]; exact h4 v
      · by_cases t : v = x
        · rw [t, new]
        · rw [same v t]; exact h5 v ((mem_insert.mp hv).resolve_left t)
  obtain ⟨mu, h1, h2, h3, _, h5⟩ := key univ
  exact ⟨mu, h1, h2, h3, fun v => h5 v (mem_univ v)⟩

end Random

/-! ## The iteration -/

section Iteration
variable {V : Type*} [LinearOrder V] [Fintype V] {χ : V → V → V → Bool}

variable (χ) in
/-- The statement that is proved by induction over `W`. -/
def Claim (W : Finset V) (s : Bool) (a b : ℕ) : Prop :=
  Thin (fun R => maxLen χ s R ≤ a ∧ maxLen χ (!s) R ≤ b)
    fun v => if v ∈ W then F a b (len χ s W v) (len χ (!s) W v) else 0

theorem Claim.symm {W : Finset V} {s : Bool} {a b : ℕ} (h : Claim χ W (!s) b a) :
    Claim χ W s a b := by
  obtain ⟨mu, h1, h2, h3, h4⟩ := h
  refine ⟨mu, h1, h2, fun R hR => ?_, fun v => ?_⟩
  · have := h3 R hR
    rw [Bool.not_not] at this
    exact this.symm
  · refine le_of_eq_of_le ?_ (h4 v)
    simp only [Bool.not_not, F_comm a b]

/-- Deleting the set of one random threshold. -/
theorem Claim.reduce {W : Finset V} {s : Bool} {a b : ℕ} (h : a < maxLen χ s W)
    (ih : ∀ W' ⊂ W, Claim χ W' s a b) : Claim χ W s a b := by
  have ne : W.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp [maxLen] at h
  have two : 2 ≤ #W := by have := maxLen_lt (χ := χ) (s := s) ne; omega
  obtain ⟨N, P, hN, _, hit, prob⟩ := step_on χ two
  obtain ⟨u, hu⟩ : ∃ u, maxLen χ s W = u + 1 := ⟨maxLen χ s W - 1, by omega⟩
  have sub : ∀ k, W \ P s k ⊂ W := by
    intro k
    obtain ⟨p, hp, e⟩ := exists_longest (χ := χ) (s := s) ne
    obtain ⟨v, hv, hk⟩ := hit s k p hp e
    exact ⟨sdiff_subset, fun t => (mem_sdiff.mp (t (hp.1 v hv))).2 hk⟩
  have short : ∀ k, ∀ v ∈ W \ P s k, len χ s (W \ P s k) v ≤ u := by
    intro k v hv
    have h1 := (len_mono (χ := χ) (s := s) (sub k).1 v).trans (len_le_maxLen (sub k |>.1 hv))
    by_contra t
    obtain ⟨p, hp, _, e⟩ := len_mem (χ := χ) (s := s) hv
    obtain ⟨x, hx, hk⟩ := hit s k p (hp.mono (sub k).1) (by omega)
    exact (mem_sdiff.mp (hp.1 x hx)).2 hk
  refine (Thin.mix hN fun k => ih _ (sub k)).mono fun v => ?_
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  split_ifs with hv
  swap
  · exact div_nonneg (sum_nonneg fun k _ => by split_ifs <;> simp [F_nonneg]) hN'.le
  set c := len χ s W v with hc
  set d := len χ (!s) W v with hd
  have cu : c ≤ u + 1 := hu ▸ len_le_maxLen hv
  have low : ((N : ℚ) - #{k | v ∈ P s k}) * F a b (min c u) d ≤
      ∑ k, if v ∈ W \ P s k then
        F a b (len χ s (W \ P s k) v) (len χ (!s) (W \ P s k) v) else 0 := by
    have cnt : (N : ℚ) - #{k | v ∈ P s k} = #{k | v ∉ P s k} := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun k => v ∈ P s k)
      rw [card_univ, Fintype.card_fin] at this
      have : (#{k | v ∈ P s k} : ℚ) + #{k | v ∉ P s k} = N := by exact_mod_cast this
      linarith
    rw [cnt, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : v ∈ P s k
    · simp [hk]
    · have hv' : v ∈ W \ P s k := mem_sdiff.mpr ⟨hv, hk⟩
      rw [ite_eq_left hk, ite_eq_left hv']
      exact F_anti a b (le_min (len_mono (sub k).1 v) (short k v hv')) (len_mono (sub k).1 v)
  rw [le_div_iff₀ hN']
  refine le_trans ?_ low
  have pr := prob s v hv
  rw [div_le_iff₀ hN', hu] at pr
  rw [← hc, ← hd] at pr
  have nn := F_nonneg a b (min c u) d
  split_ifs at pr with e
  · rw [show min c u = u by omega] at nn ⊢
    rw [e, F_step b d (by omega)]
    have pos : (0 : ℚ) < ((u + 1 : ℕ) : ℚ) + d := by positivity
    have : ((u + 1 : ℕ) : ℚ) / ((u + 1 : ℕ) + d) = 1 - (d : ℚ) / ((u + 1 : ℕ) + d) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self pos.ne']
    rw [this]
    calc _ = ((N : ℚ) - d / ((u + 1 : ℕ) + d) * N) * F a b u d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left pr _) nn
  · rw [show min c u = c by omega] at nn ⊢
    nlinarith

theorem claim (W : Finset V) : ∀ s a b, Claim χ W s a b := by
  induction W using Finset.strongInduction with
  | H W ih =>
    intro s a b
    rcases Nat.lt_or_ge a (maxLen χ s W) with h | h
    · exact Claim.reduce h fun W' h' => ih W' h' s a b
    rcases Nat.lt_or_ge b (maxLen χ (!s) W) with h' | h'
    · exact Claim.symm (Claim.reduce h' fun W' h' => ih W' h' (!s) b a)
    refine (Thin.const (W := W) ⟨h, h'⟩).mono fun v => ?_
    split_ifs with hv
    · exact (F_self ((len_le_maxLen hv).trans h) ((len_le_maxLen hv).trans h')).le
    · exact le_rfl

end Iteration

/-! ## Main results

`V` is a finite linear order and `χ` colours its triples `x < y < z` with `true` (positive) or
`false` (negative). For a vertex `v` write `c v = len χ true univ v` and `d v = len χ false univ v`,
and `U = maxLen χ true univ`, `A = maxLen χ false univ`. -/

section Main
variable {V : Type*} [LinearOrder V] [Fintype V] (χ : V → V → V → Bool)

/-- **One step.** On at least two vertices there are `N > 0` pairs of disjoint sets `P k`, `Q k`
such that every `P k` meets all longest positive paths, every `Q k` meets all longest negative paths, and
for uniformly random `k` a vertex `v` lies in `P k` with probability at most `d v / (U + d v)` if
`c v = U` and never otherwise, and in `Q k` with probability at most `c v / (A + c v)` if `d v = A`
and never otherwise. -/
theorem step (hV : 2 ≤ Fintype.card V) :
    ∃ (N : ℕ) (P Q : Fin N → Finset V), 0 < N ∧ (∀ k, Disjoint (P k) (Q k)) ∧
      (∀ k p, IsPath χ true univ p → p.length = maxLen χ true univ + 1 → ∃ v ∈ p, v ∈ P k) ∧
      (∀ k p, IsPath χ false univ p → p.length = maxLen χ false univ + 1 → ∃ v ∈ p, v ∈ Q k) ∧
      (∀ v, (#{k | v ∈ P k} : ℚ) / N ≤ if len χ true univ v = maxLen χ true univ then
        (len χ false univ v : ℚ) / (maxLen χ true univ + len χ false univ v) else 0) ∧
      (∀ v, (#{k | v ∈ Q k} : ℚ) / N ≤ if len χ false univ v = maxLen χ false univ then
        (len χ true univ v : ℚ) / (maxLen χ false univ + len χ true univ v) else 0) := by
  obtain ⟨N, P, hN, dis, hit, prob⟩ := step_on χ (W := univ) hV
  exact ⟨N, P true, P false, hN, dis, hit true, hit false, fun v => prob true v (mem_univ v),
    fun v => prob false v (mem_univ v)⟩

/-- **Sharp local thinning.** For all `a` and `b` there is a random set `R` of vertices, with
distribution `mu`, inside which all positive paths have at most `a` edges and all negative paths at
most `b` edges, and which contains each vertex `v` with probability exactly
`B (min a (c v)) (min b (d v)) / B (c v) (d v)`. -/
theorem thinning (a b : ℕ) :
    ∃ mu : Finset V → ℚ, (∀ R, 0 ≤ mu R) ∧ ∑ R, mu R = 1 ∧
      (∀ R, mu R ≠ 0 → maxLen χ true R ≤ a ∧ maxLen χ false R ≤ b) ∧
      ∀ v, ∑ R with v ∈ R, mu R =
        (B (min a (len χ true univ v)) (min b (len χ false univ v)) : ℚ) /
          B (len χ true univ v) (len χ false univ v) := by
  have h : Thin (fun R => maxLen χ true R ≤ a ∧ maxLen χ false R ≤ b)
      fun v => F a b (len χ true univ v) (len χ false univ v) := by
    refine (claim (χ := χ) univ true a b).mono fun v => ?_
    simp
  exact h.exact (fun R R' s g => ⟨(maxLen_mono s).trans g.1, (maxLen_mono s).trans g.2⟩)
    fun v => F_nonneg _ _ _ _

/-- For arbitrary weights some valid set keeps at least the sum of the weights times the factors.
The weights lie in any ordered field, for example in `ℚ` or `ℝ`, and may be negative. -/
theorem weighted {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (w : V → K)
    (a b : ℕ) : ∃ R : Finset V, maxLen χ true R ≤ a ∧ maxLen χ false R ≤ b ∧
      ∑ v, w v * ((B (min a (len χ true univ v)) (min b (len χ false univ v)) : K) /
        B (len χ true univ v) (len χ false univ v)) ≤ ∑ v ∈ R, w v := by
  obtain ⟨mu, h1, h2, h3, h4⟩ := thinning χ a b
  set c := ∑ v, w v * ((B (min a (len χ true univ v)) (min b (len χ false univ v)) : K) /
    B (len χ true univ v) (len χ false univ v)) with hc
  have mean : ∑ R, (mu R : K) * ∑ v ∈ R, w v = c := by
    have e : ∀ v, ((B (min a (len χ true univ v)) (min b (len χ false univ v)) : K) /
        B (len χ true univ v) (len χ false univ v)) = ∑ R with v ∈ R, (mu R : K) := by
      intro v
      have := congrArg (fun x : ℚ => (x : K)) (h4 v)
      push_cast at this
      exact this.symm
    calc ∑ R, (mu R : K) * ∑ v ∈ R, w v
        = ∑ R, ∑ v, w v * (if v ∈ R then (mu R : K) else 0) := by
          refine sum_congr rfl fun R _ => ?_
          simp only [mul_ite, mul_zero]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
          exact sum_congr rfl fun v _ => mul_comm _ _
      _ = ∑ v, ∑ R, w v * (if v ∈ R then (mu R : K) else 0) := sum_comm
      _ = c := sum_congr rfl fun v _ => by rw [← mul_sum, ← sum_filter, e v]
  have total : ∑ R, (mu R : K) = 1 := by exact_mod_cast congrArg (fun x : ℚ => (x : K)) h2
  by_contra t
  push Not at t
  have lt : ∑ R, (mu R : K) * ∑ v ∈ R, w v < ∑ R, (mu R : K) * c := by
    refine sum_lt_sum (fun R _ => ?_) ?_
    · by_cases z : mu R = 0
      · simp [z]
      · exact mul_le_mul_of_nonneg_left (t R (h3 R z).1 (h3 R z).2).le (by exact_mod_cast h1 R)
    · obtain ⟨R, _, z⟩ := exists_ne_zero_of_sum_ne_zero (by rw [h2]; exact one_ne_zero)
      exact ⟨R, mem_univ R, mul_lt_mul_of_pos_left (t R (h3 R z).1 (h3 R z).2)
        (by exact_mod_cast (h1 R).lt_of_ne' z)⟩
  rw [mean, ← sum_mul, total, one_mul] at lt
  exact lt_irrefl _ lt

/-- **The local inequality.** The reciprocals of the local binomial coefficients add up to at most
one. -/
theorem localized : ∑ v, (1 : ℚ) / B (len χ true univ v) (len χ false univ v) ≤ 1 := by
  obtain ⟨R, h1, h2, h⟩ := weighted χ (fun _ => (1 : ℚ)) 0 0
  have small : #R ≤ 1 := by
    by_contra t
    have := maxLen_pos (χ := χ) (W := R) (by omega) true
    omega
  simp only [Nat.zero_min, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  have e : B 0 0 = 1 := rfl
  rw [e, Nat.cast_one] at h
  exact h.trans (by exact_mod_cast small)

/-- **The cups–caps theorem** of Erdős and Szekeres, for all colourings of triples. -/
theorem cups_caps : Fintype.card V ≤ B (maxLen χ true univ) (maxLen χ false univ) := by
  have pos : (0 : ℚ) < B (maxLen χ true univ) (maxLen χ false univ) := by
    exact_mod_cast B_pos _ _
  have h : ∑ _v : V, (1 : ℚ) / B (maxLen χ true univ) (maxLen χ false univ) ≤ 1 := by
    refine (sum_le_sum fun v _ => ?_).trans (localized χ)
    refine one_div_le_one_div_of_le (by exact_mod_cast B_pos _ _) ?_
    exact_mod_cast B_mono (len_le_maxLen (mem_univ v)) (len_le_maxLen (mem_univ v))
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_le_one pos] at h
  exact_mod_cast h

/-- A cheap set that meets all longest paths of colour `s`: only vertices on such paths are charged,
each with its own bound. -/
theorem weighted_transversal {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hV : 2 ≤ Fintype.card V) (s : Bool) (w : V → K) (hw : ∀ v, 0 ≤ w v) :
    ∃ T : Finset V, (∀ p, IsPath χ s univ p → p.length = maxLen χ s univ + 1 → ∃ v ∈ p, v ∈ T) ∧
      ∑ v ∈ T, w v ≤ ∑ v with len χ s univ v = maxLen χ s univ,
        w v * ((len χ (!s) univ v : K) / (maxLen χ s univ + len χ (!s) univ v)) := by
  obtain ⟨N, P, hN, _, hit, prob⟩ := step_on χ (W := univ) hV
  have hN' : (0 : K) < N := by exact_mod_cast hN
  set c := ∑ v with len χ s univ v = maxLen χ s univ,
    w v * ((len χ (!s) univ v : K) / (maxLen χ s univ + len χ (!s) univ v)) with hc
  by_contra t
  push Not at t
  have lt : ∑ _k : Fin N, c < ∑ k, ∑ v ∈ P s k, w v :=
    sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, mem_univ _⟩ fun k _ => t (P s k) (hit s k)
  have le : ∑ k, ∑ v ∈ P s k, w v ≤ N * c := by
    have e : ∑ k, ∑ v ∈ P s k, w v = ∑ v, w v * #{k | v ∈ P s k} := by
      have : ∀ k, ∑ v ∈ P s k, w v = ∑ v, if v ∈ P s k then w v else 0 := fun k => by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [sum_congr rfl fun k _ => this k, sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [e, hc, sum_filter, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have h := prob s v (mem_univ v)
    have cast : ∀ x : ℚ, (#{k | v ∈ P s k} : ℚ) / N ≤ x →
        w v * #{k | v ∈ P s k} ≤ N * (w v * (x : K)) := by
      intro x hx
      have hx := (Rat.cast_le (K := K)).mpr hx
      push_cast at hx
      rw [div_le_iff₀ hN'] at hx
      exact (mul_le_mul_of_nonneg_left hx (hw v)).trans_eq (by ring)
    by_cases hl : len χ s univ v = maxLen χ s univ
    · rw [ite_eq_left hl] at h ⊢
      refine (cast _ h).trans_eq ?_
      push_cast
      rfl
    · rw [ite_eq_right hl] at h ⊢
      simpa using cast 0 h
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lt
  exact absurd (lt.trans_le le) (lt_irrefl _)

/-- **Transversal.** At most `|V| * A / (U + A)` vertices meet all longest positive paths; the same
holds with the colours exchanged (`s = false`). The bound is stated without division, so that it
also covers `|V| ≤ 1`, where `U = A = 0`. -/
theorem transversal (s : Bool) :
    ∃ T : Finset V, (∀ p, IsPath χ s univ p → p.length = maxLen χ s univ + 1 → ∃ v ∈ p, v ∈ T) ∧
      #T * (maxLen χ s univ + maxLen χ (!s) univ) ≤ Fintype.card V * maxLen χ (!s) univ := by
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h | h
  · refine ⟨univ, fun p _ e => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (l := p) (by omega)
      exact ⟨v, hv, mem_univ v⟩
    · have z : ∀ s, maxLen χ s univ = 0 := by
        intro s
        rcases (univ : Finset V).eq_empty_or_nonempty with e | e
        · rw [e]; rfl
        · have := maxLen_lt (χ := χ) (s := s) e
          rw [card_univ] at this
          omega
      simp [z]
  · obtain ⟨T, hT, hw⟩ := weighted_transversal χ h s (fun _ => (1 : ℚ)) fun _ => zero_le_one
    refine ⟨T, hT, ?_⟩
    have pos : 0 < maxLen χ s univ := maxLen_pos h s
    have le : ∑ v with len χ s univ v = maxLen χ s univ,
        (1 : ℚ) * ((len χ (!s) univ v : ℚ) / (maxLen χ s univ + len χ (!s) univ v)) ≤
        ∑ _v : V, (maxLen χ (!s) univ : ℚ) / (maxLen χ s univ + maxLen χ (!s) univ) := by
      refine (sum_le_sum fun v _ => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => by positivity)
      have l := len_le_maxLen (χ := χ) (s := !s) (mem_univ v)
      rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_cast
      nlinarith
    have := hw.trans le
    rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_div_assoc',
      le_div_iff₀ (by positivity)] at this
    exact_mod_cast this

end Main

/-! ## Colourings of the largest size, or one vertex short -/

section Extremal
variable {V : Type*} [LinearOrder V]

/-- If no triple in `R` has the other colour, then `R` itself is a path. So `R` has at most
`len χ s R v + 1` elements, for each of its elements `v`. -/
theorem card_le_len {χ : V → V → V → Bool} {s : Bool} {R : Finset V} (h : maxLen χ (!s) R ≤ 1)
    {v : V} (hv : v ∈ R) : #R ≤ len χ s R v + 1 := by
  have hp : IsPath χ s R R.sort := by
    refine ⟨fun x hx => (mem_sort _).mp hx, (sortedLT_sort R).pairwise, fun x y z t => ?_⟩
    by_contra c
    have sub : ∀ w ∈ [x, y, z], w ∈ R := fun w hw => (mem_sort _).mp (t.subset hw)
    have lt : x < y ∧ y < z := by
      have := (sortedLT_sort R).pairwise.sublist t.sublist
      simp only [List.pairwise_cons, List.mem_cons] at this
      exact ⟨this.1 y (.inl rfl), this.2.1 z (.inl rfl)⟩
    have : IsPath χ (!s) R [x, y, z] := isPath_cons.mpr ⟨sub x (by simp), lt.1,
      by revert c; cases χ x y z <;> cases s <;> simp,
      isPath_pair.mpr ⟨sub y (by simp), sub z (by simp), lt.2⟩⟩
    have := this.le_maxLen (m := 2) rfl
    omega
  have pos := card_pos.mpr ⟨v, hv⟩
  have := le_len (m := #R - 1) hp ((mem_sort _).mpr hv) (by rw [length_sort]; omega)
  omega

variable [Fintype V] (χ : V → V → V → Bool)

/-- The sum of the probabilities of the vertices is the mean size of the random set. -/
theorem sum_incl (mu : Finset V → ℚ) :
    ∑ v, ∑ R with v ∈ R, mu R = ∑ R, mu R * #R := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

omit [LinearOrder V] in
/-- A bound for all sets of the support is a bound for the mean. -/
theorem mean_le {mu : Finset V → ℚ} (h1 : ∀ R, 0 ≤ mu R) (h2 : ∑ R, mu R = 1) {g : Finset V → ℚ}
    {m : ℚ} (h : ∀ R, mu R ≠ 0 → g R ≤ m) : ∑ R, mu R * g R ≤ m := by
  calc ∑ R, mu R * g R ≤ ∑ R, mu R * m := by
        refine sum_le_sum fun R _ => ?_
        by_cases z : mu R = 0
        · simp [z]
        · exact mul_le_mul_of_nonneg_left (h R z) (h1 R)
    _ = m := by rw [← sum_mul, h2, one_mul]

theorem B00 : B 0 0 = 1 := rfl

/-- The cups–caps theorem inside a subset. -/
theorem card_le (R : Finset V) : #R ≤ B (maxLen χ true R) (maxLen χ false R) := by
  obtain ⟨mu, h1, h2, h3, h4⟩ := claim (χ := χ) R true 0 0
  have small : ∀ T, mu T ≠ 0 → (#T : ℚ) ≤ 1 := by
    intro T hT
    by_contra t
    have t : 2 ≤ #T := by
      have : 1 < #T := by exact_mod_cast not_le.mp t
      exact this
    have := maxLen_pos (χ := χ) t true
    have := (h3 T hT).1
    omega
  have pos : (0 : ℚ) < B (maxLen χ true R) (maxLen χ false R) := by exact_mod_cast B_pos _ _
  have low : (#R : ℚ) * (1 / B (maxLen χ true R) (maxLen χ false R)) ≤
      ∑ v, ∑ T with v ∈ T, mu T := by
    generalize hx : (1 : ℚ) / B (maxLen χ true R) (maxLen χ false R) = x
    have e : (#R : ℚ) * x = ∑ v, if v ∈ R then x else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    rw [e]
    refine sum_le_sum fun v _ => ?_
    have h4 := h4 v
    simp only [Bool.not_true] at h4
    split_ifs at h4 ⊢ with hv
    · have h5 := F_anti 0 0 (len_le_maxLen (χ := χ) (s := true) hv)
        (len_le_maxLen (χ := χ) (s := false) hv)
      have h6 : F 0 0 (maxLen χ true R) (maxLen χ false R) = x := by
        rw [F, Nat.zero_min, Nat.zero_min, ← hx, B00, Nat.cast_one]
      exact h6 ▸ h5.trans h4
    · exact h4
  rw [sum_incl, mul_one_div] at low
  have := low.trans (mean_le h1 h2 small)
  rw [div_le_one pos] at this
  exact_mod_cast this

/-- **Optimality.** Suppose that `c v = c` and `d v = d` for all vertices and that `V` has the
largest possible size `B c d`. If a random set with the two bounds contains every vertex with at
least the probability in `thinning`, then it contains every vertex with exactly this probability.
In other words, no entry can be increased while the others are kept. -/
theorem sharp_eq {c d : ℕ} (hc : ∀ v, len χ true univ v = c) (hd : ∀ v, len χ false univ v = d)
    (hV : Fintype.card V = B c d) (a b : ℕ) (mu : Finset V → ℚ) (h1 : ∀ R, 0 ≤ mu R)
    (h2 : ∑ R, mu R = 1) (h3 : ∀ R, mu R ≠ 0 → maxLen χ true R ≤ a ∧ maxLen χ false R ≤ b)
    (h : ∀ v, (B (min a c) (min b d) : ℚ) / B c d ≤ ∑ R with v ∈ R, mu R) (v : V) :
    ∑ R with v ∈ R, mu R = (B (min a c) (min b d) : ℚ) / B c d := by
  have size : ∀ R, mu R ≠ 0 → (#R : ℚ) ≤ B (min a c) (min b d) := by
    intro R hR
    have hc' : maxLen χ true R ≤ c :=
      maxLen_le_iff.mpr fun u _ => (len_mono (subset_univ R) u).trans (hc u).le
    have hd' : maxLen χ false R ≤ d :=
      maxLen_le_iff.mpr fun u _ => (len_mono (subset_univ R) u).trans (hd u).le
    exact_mod_cast (card_le χ R).trans (B_mono (le_min (h3 R hR).1 hc') (le_min (h3 R hR).2 hd'))
  have total : ∑ _v : V, (B (min a c) (min b d) : ℚ) / B c d = B (min a c) (min b d) := by
    have : (B c d : ℚ) ≠ 0 := by exact_mod_cast (B_pos c d).ne'
    rw [sum_const, card_univ, hV, nsmul_eq_mul, mul_div_cancel₀ _ this]
  have eq : ∑ _v : V, (B (min a c) (min b d) : ℚ) / B c d = ∑ v, ∑ R with v ∈ R, mu R := by
    refine le_antisymm (sum_le_sum fun v _ => h v) ?_
    rw [sum_incl, total]
    exact mean_le h1 h2 size
  exact ((sum_eq_sum_iff_of_le fun v _ => h v).mp eq v (mem_univ v)).symm

/-- **Optimality, short form.** If `c v = c` and `d v = d` for all vertices and `V` has the largest
possible size `B c d`, then no random set with the two bounds contains every vertex with a larger
probability than the one in `thinning`. -/
theorem sharp {c d : ℕ} (hc : ∀ v, len χ true univ v = c) (hd : ∀ v, len χ false univ v = d)
    (hV : Fintype.card V = B c d) (a b : ℕ) (mu : Finset V → ℚ) (h1 : ∀ R, 0 ≤ mu R)
    (h2 : ∑ R, mu R = 1) (h3 : ∀ R, mu R ≠ 0 → maxLen χ true R ≤ a ∧ maxLen χ false R ≤ b) :
    ¬ ∀ v, (B (min a c) (min b d) : ℚ) / B c d < ∑ R with v ∈ R, mu R := by
  intro h
  have pos : 0 < Fintype.card V := hV ▸ B_pos c d
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
  exact (h v).ne' (sharp_eq χ hc hd hV a b mu h1 h2 h3 (fun v => (h v).le) v)

/-- One colour of `one_short`. -/
theorem one_short_aux (s : Bool)
    (h : B (maxLen χ s univ) (maxLen χ (!s) univ) ≤ Fintype.card V + 1) (v : V) :
    len χ s univ v = maxLen χ s univ := by
  refine le_antisymm (len_le_maxLen (mem_univ v)) ?_
  by_contra lt
  rcases Nat.lt_or_ge 1 (maxLen χ (!s) univ) with hD | hD
  swap
  · have h1 := card_le_len hD (mem_univ v)
    have h2 := maxLen_lt (χ := χ) (s := s) ⟨v, mem_univ v⟩
    omega
  obtain ⟨u, hu⟩ : ∃ u, maxLen χ s univ = u + 1 := ⟨maxLen χ s univ - 1, by omega⟩
  obtain ⟨mu, h1, h2, h3, h4⟩ := claim (χ := χ) univ s (u + 1) 1
  rw [hu] at h lt
  set D := maxLen χ (!s) univ with hDdef
  set q : V → ℚ := fun x => ∑ R with x ∈ R, mu R with hq
  have h4 : ∀ x, F (u + 1) 1 (len χ s univ x) (len χ (!s) univ x) ≤ q x := fun x => by
    simpa using h4 x
  have B1 : ∀ n, B n 1 = n + 1 := fun n => by simp [B]
  have N0 : (0 : ℚ) < B (u + 1) D := by exact_mod_cast B_pos _ _
  -- every vertex has probability at least `(C + 1) / N`
  have all : ∀ x, ((u : ℚ) + 2) / B (u + 1) D ≤ q x := by
    intro x
    refine le_of_eq_of_le ?_ ((F_anti (u + 1) 1 (hu ▸ len_le_maxLen (mem_univ x))
      (len_le_maxLen (mem_univ x))).trans (h4 x))
    rw [F, min_self, min_eq_left hD.le, B1]
    push_cast; ring
  -- and `v` has probability at least `(C + D) / N`
  have one : ((u : ℚ) + 1 + D) / B (u + 1) D ≤ q v := by
    refine le_of_eq_of_le ?_ ((F_anti (u + 1) 1 (show _ ≤ u by omega)
      (len_le_maxLen (mem_univ v))).trans (h4 v))
    have e : ((u : ℚ) + 1) * B (u + 1) D = (u + 1 + D) * B u D := by exact_mod_cast B_succ u D
    have N1 : (B u D : ℚ) ≠ 0 := by exact_mod_cast (B_pos u D).ne'
    rw [F, min_eq_right (Nat.le_succ u), min_eq_left hD.le, B1, div_eq_div_iff N0.ne' N1, ← e]
    push_cast; ring
  -- a set of the family that contains `v` has at most `C` elements
  have up : (∑ x, q x) + q v ≤ (u : ℚ) + 2 := by
    have e : (∑ x, q x) + q v = ∑ R, mu R * ((#R : ℚ) + if v ∈ R then 1 else 0) := by
      simp only [hq, mul_add, sum_add_distrib]
      rw [sum_incl, sum_filter]
      simp
    rw [e]
    refine mean_le h1 h2 fun R hR => ?_
    obtain ⟨k1, k2⟩ := h3 R hR
    split_ifs with hv
    · have := card_le_len k2 hv
      have := len_mono (χ := χ) (s := s) (subset_univ R) v
      have : #R + 1 ≤ u + 2 := by omega
      exact_mod_cast this
    · rcases R.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp; positivity
      · have := card_le_len k2 hx
        have := len_le_maxLen (χ := χ) (s := s) hx
        have : #R + 0 ≤ u + 2 := by omega
        exact_mod_cast this
  have low : ((Fintype.card V : ℚ) - 1) * ((u + 2) / B (u + 1) D) + q v ≤ ∑ x, q x := by
    rw [← sum_erase_add _ _ (mem_univ v)]
    have c : (Fintype.card V : ℚ) - 1 = #(univ.erase v) := by
      rw [card_erase_of_mem (mem_univ v), card_univ,
        Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩), Nat.cast_one]
    rw [c, ← nsmul_eq_mul, ← sum_const]
    exact add_le_add (sum_le_sum fun x _ => all x) le_rfl
  have fin : ((Fintype.card V : ℚ) - 1) * ((u + 2) / B (u + 1) D) +
      2 * ((u + 1 + D) / B (u + 1) D) ≤ u + 2 := by linarith
  have h : (B (u + 1) D : ℚ) ≤ Fintype.card V + 1 := by exact_mod_cast h
  have hD : (2 : ℚ) ≤ D := by exact_mod_cast hD
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ N0] at fin
  have := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ u + 2 by positivity)
  linarith

/-- **One vertex short.** If `V` has at most one vertex fewer than the cups–caps theorem allows for
its longest paths, then every vertex lies on a longest path of each colour. -/
theorem one_short (h : B (maxLen χ true univ) (maxLen χ false univ) ≤ Fintype.card V + 1) (v : V) :
    len χ true univ v = maxLen χ true univ ∧ len χ false univ v = maxLen χ false univ :=
  ⟨one_short_aux χ true h v, one_short_aux χ false (by rw [B_comm]; exact h) v⟩

theorem B_lt (c : ℕ) {d : ℕ} (hd : 1 ≤ d) : B c d < B (c + 1) d := by
  have h1 := B_succ c d
  have h2 := B_pos c d
  by_contra t
  nlinarith [Nat.mul_le_mul_left (c + 1) (not_lt.mp t)]

/-- In a colouring of the largest possible size `B c d`, with `c, d ≥ 1`, every vertex has
`c v = c` and `d v = d`. So `sharp` applies to all these colourings. -/
theorem extremal {c d : ℕ} (hc1 : 1 ≤ c) (hd1 : 1 ≤ d) (hc : ∀ v, len χ true univ v ≤ c)
    (hd : ∀ v, len χ false univ v ≤ d) (hV : Fintype.card V = B c d) (v : V) :
    len χ true univ v = c ∧ len χ false univ v = d := by
  have hC : maxLen χ true univ ≤ c := maxLen_le_iff.mpr fun v _ => hc v
  have hD : maxLen χ false univ ≤ d := maxLen_le_iff.mpr fun v _ => hd v
  have big := cups_caps χ
  obtain ⟨e1, e2⟩ := one_short χ (((B_mono hC hD).trans hV.ge).trans (Nat.le_succ _)) v
  rw [e1, e2]
  constructor
  · by_contra t
    obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have := B_mono (show maxLen χ true univ ≤ c by omega) hD
    have := B_lt c hd1
    omega
  · by_contra t
    obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have := B_mono hC (show maxLen χ false univ ≤ d by omega)
    have := B_lt d hc1
    rw [B_comm d, B_comm (d + 1)] at this
    omega

end Extremal

end Thinning
