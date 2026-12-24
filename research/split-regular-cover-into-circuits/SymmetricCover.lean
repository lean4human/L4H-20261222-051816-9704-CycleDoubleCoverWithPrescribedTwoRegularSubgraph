import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

-- The edge-incidence function and cycle predicate have exactly the types
-- used by the frozen proposition, including for parallel edges.
variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

open scoped symmDiff

def incidenceDegree (a b : E → V) (D : Finset E) (v : V) : ℕ :=
  (D.filter fun e => a e = v ∨ b e = v).card

def coverCycle (a b : E → V) (D : Finset E) : Prop :=
  ∀ v, incidenceDegree a b D v = 0 ∨ incidenceDegree a b D v = 2

omit [Fintype E] in
private theorem card_symm_diff_add_two_inter (s t : Finset E) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · have h1 := Finset.card_sdiff_add_card_inter s t
    have h2 := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm t s] at h2
    omega
  · exact Finset.disjoint_left.mpr (by simp [Finset.mem_sdiff]; aesop)

theorem cycle_symm_diff (a b : E → V)
    (cubic : ∀ v, incidenceDegree a b Finset.univ v = 3)
    (A C : Finset E) (hA : coverCycle a b A) (hC : coverCycle a b C) :
    coverCycle a b (A ∆ C) := by
  intro v
  let P (e : E) : Prop := a e = v ∨ b e = v
  let s := A.filter P
  let t := C.filter P
  have hfilter : (A ∆ C).filter P = s ∆ t := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff, s, t]
    tauto
  have hsubset : (s ∆ t) ⊆ Finset.univ.filter P := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h.1).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h.1).2⟩
  have hcard := Finset.card_le_card hsubset
  change (s ∆ t).card ≤ incidenceDegree a b Finset.univ v at hcard
  rw [cubic v] at hcard
  have h1 : s.card = 0 ∨ s.card = 2 := hA v
  have h2 : t.card = 0 ∨ t.card = 2 := hC v
  have hc := card_symm_diff_add_two_inter s t
  change ((A ∆ C).filter P).card = 0 ∨ ((A ∆ C).filter P).card = 2
  rw [hfilter]
  omega

/-- Toggle every member of a triple of cycles by the prescribed cycle. -/
def fiveFromTriple (C : Finset E) (A : Fin 3 → Finset E) (i : Fin 5) : Finset E :=
  if i.val = 0 then C
  else if hi : i.val < 4 then A ⟨i.val - 1, by omega⟩ ∆ C
  else ∅

private def fiveBits (c : Bool) (f : Fin 3 → Bool) (i : Fin 5) : Bool :=
  if i.val = 0 then c
  else if hi : i.val < 4 then Bool.xor (f ⟨i.val-1, by omega⟩) c
  else false

private theorem fiveBits_count :
    ∀ (c : Bool) (f : Fin 3 → Bool),
      (Finset.univ.filter fun i => f i = true).card = 2 →
      (Finset.univ.filter fun i => fiveBits c f i = true).card = 2 := by decide

theorem extend_triple_to_prescribe_cycle (a b : E → V)
    (cubic : ∀ v, incidenceDegree a b Finset.univ v = 3)
    (A : Fin 3 → Finset E) (C : Finset E)
    (hA : ∀ i, coverCycle a b (A i))
    (hCover : ∀ e, (Finset.univ.filter fun i => e ∈ A i).card = 2)
    (hC : coverCycle a b C) :
    ∃ D : Fin 5 → Finset E, (∀ i, coverCycle a b (D i)) ∧
      (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ C ⊆ D 0 := by
  classical
  refine ⟨fiveFromTriple C A, ?_, ?_, ?_⟩
  · intro i
    unfold fiveFromTriple
    split
    · exact hC
    split
    · exact cycle_symm_diff a b cubic _ C (hA _) hC
    · intro v
      left
      simp [incidenceDegree]
  · intro e
    let f (i : Fin 3) : Bool := decide (e ∈ A i)
    let c : Bool := decide (e ∈ C)
    have h : (Finset.univ.filter fun i => f i = true).card = 2 := by
      simpa [f] using hCover e
    convert fiveBits_count c f h using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold fiveFromTriple fiveBits
    split <;> rename_i h0
    · simp [c]
    split <;> rename_i hi
    · simp only [Finset.mem_symmDiff, f, c]
      by_cases h1 : e ∈ A ⟨i.val - 1, by omega⟩ <;> by_cases h2 : e ∈ C <;>
        simp [h1, h2]
    · simp
  · simp [fiveFromTriple]

#print axioms extend_triple_to_prescribe_cycle

/-- The three paired color classes give a triple cover, and toggling it
allows an arbitrary prescribed cycle. -/
theorem prescribe_in_three_edge_colored_graph
    (a b : E → V) (color : E → Fin 3)
    (cubic : ∀ v, incidenceDegree a b Finset.univ v = 3)
    (proper : ∀ v (c : Fin 3), ∃! e, (a e = v ∨ b e = v) ∧ color e = c)
    (C : Finset E) (hC : coverCycle a b C) :
    ∃ D : Fin 5 → Finset E, (∀ i, coverCycle a b (D i)) ∧
      (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ C ⊆ D 0 := by
  classical
  let A (i : Fin 3) := Finset.univ.filter (fun e => color e ≠ i)
  refine extend_triple_to_prescribe_cycle a b cubic A C ?_ ?_ hC
  · intro i v
    right
    let P (e : E) := a e = v ∨ b e = v
    let s := Finset.univ.filter P
    let same := s.filter (fun e => color e = i)
    obtain ⟨edge, edgeSpec, unique⟩ := proper v i
    have hs : same = {edge} := by
      ext e
      simp only [same, s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨unique _, fun h => h.symm ▸ edgeSpec⟩
    have hs3 : s.card = 3 := cubic v
    have part := Finset.card_filter_add_card_filter_not (s := s) (p := fun e => color e = i)
    change same.card + (s.filter fun e => color e ≠ i).card = s.card at part
    rw [hs, Finset.card_singleton, hs3] at part
    unfold incidenceDegree
    have hfilter : (A i).filter P = s.filter (fun e => color e ≠ i) := by
      ext e
      simp [A, s, and_comm]
    change ((A i).filter P).card = 2
    rw [hfilter]
    omega
  · intro e
    have h : ∀ c : Fin 3, (Finset.univ.filter fun i => c ≠ i).card = 2 := by decide
    simpa [A] using h (color e)

#print axioms prescribe_in_three_edge_colored_graph
