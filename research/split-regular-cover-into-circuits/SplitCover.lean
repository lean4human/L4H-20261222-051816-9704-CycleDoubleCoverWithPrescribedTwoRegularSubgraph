import RegularComponents
import SymmetricCover
import Mathlib.Data.Fintype.Powerset

open Finset
namespace Prescribed

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
variable (a b : E → V)

/-- Two vertices are in the same component exactly when no cut closed
under the edges of the given set separates them. -/
def component (D : Finset E) (v : V) : Set V :=
  {w | ∀ U : Set V, (∀ e ∈ D, a e ∈ U ↔ b e ∈ U) → (v ∈ U ↔ w ∈ U)}

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
private theorem component_closed {D : Finset E} {v : V} {e : E}
    (he : e ∈ D) : a e ∈ component a b D v ↔ b e ∈ component a b D v := by
  constructor <;> intro h U hU
  · exact (h U hU).trans (hU e he)
  · exact (h U hU).trans (hU e he).symm

omit [Fintype E] [DecidableEq E] in
theorem exists_circuit_containing {D : Finset E} (hD : regular a b D) {e : E}
    (he : e ∈ D) : ∃ C : Finset E, C ⊆ D ∧ e ∈ C ∧ circuit a b C := by
  classical
  let A := component a b D (a e)
  let C := D.filter fun d => a d ∈ A
  have ha : a e ∈ A := fun U hU => Iff.rfl
  have heC : e ∈ C := mem_filter.mpr ⟨he, ha⟩
  have subC : C ⊆ D := filter_subset _ _
  have closedA (d : E) (hd : d ∈ D) : a d ∈ A ↔ b d ∈ A :=
    component_closed a b hd
  have ends (d : E) (hd : d ∈ C) : a d ∈ A ∧ b d ∈ A :=
    ⟨(mem_filter.mp hd).2, (closedA d (subC hd)).mp (mem_filter.mp hd).2⟩
  have supportSub : support a b C ⊆ A := by
    intro v hv
    obtain ⟨d, hd⟩ := hv
    rcases (mem_filter.mp hd).2 with h | h
    · exact h ▸ (ends d (mem_filter.mp hd).1).1
    · exact h ▸ (ends d (mem_filter.mp hd).1).2
  have hC : regular a b C := by
    intro v
    by_cases h : v ∈ A
    · have eq : incident a b C v = incident a b D v := by
        ext d
        constructor
        · intro hd
          exact mem_filter.mpr ⟨subC (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
        · intro hd
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hd).1, ?_⟩, (mem_filter.mp hd).2⟩
          rcases (mem_filter.mp hd).2 with h' | h'
          · exact h' ▸ h
          · exact (closedA d (mem_filter.mp hd).1).mpr (h' ▸ h)
      rw [eq]
      exact hD v
    · left
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact h (supportSub ⟨d, hd⟩)
  refine ⟨C, subC, heC, ⟨⟨e, heC⟩, hC, ?_⟩⟩
  intro U hU v hv w hw
  let U' : Set V := U ∩ A
  have hclosed : ∀ d ∈ D, a d ∈ U' ↔ b d ∈ U' := by
    intro d hd
    by_cases h : a d ∈ A
    · have hdC : d ∈ C := mem_filter.mpr ⟨hd, h⟩
      have hends := supports_endpoints a b hdC
      have hu := hU d hdC hends.1 hends.2
      have hb := (closedA d hd).mp h
      change (a d ∈ U ∧ a d ∈ A) ↔ (b d ∈ U ∧ b d ∈ A)
      tauto
    · have hb : b d ∉ A := fun hb => h ((closedA d hd).mpr hb)
      change (a d ∈ U ∧ a d ∈ A) ↔ (b d ∈ U ∧ b d ∈ A)
      tauto
  have hv' := (supportSub hv : v ∈ component a b D (a e)) U' hclosed
  have hw' := (supportSub hw : w ∈ component a b D (a e)) U' hclosed
  have hvA := supportSub hv
  have hwA := supportSub hw
  have h := hv'.symm.trans hw'
  change (v ∈ U ∧ v ∈ A) ↔ (w ∈ U ∧ w ∈ A) at h
  tauto

omit [Fintype E] [DecidableEq E] in
/-- Two circuits inside the same regular member that share an edge
coincide. -/
theorem circuit_unique_of_mem_regular {C C' D : Finset E}
    (hC : circuit a b C) (hC' : circuit a b C') (hD : regular a b D)
    (hsub : C ⊆ D) (hsub' : C' ⊆ D) {e : E} (he : e ∈ C) (he' : e ∈ C') :
    C = C' := by
  have contained : ∀ {X Y : Finset E}, circuit a b X → circuit a b Y →
      X ⊆ D → Y ⊆ D → e ∈ X → e ∈ Y → X ⊆ Y := by
    intro X Y hX hY hXD hYD heX heY f hf
    have closed : ∀ d ∈ X, a d ∈ support a b Y ↔ b d ∈ support a b Y :=
      fun d hd => closed_support a b hY.2.1 hD hYD (hXD hd)
    have h := hX.2.2 (support a b Y) (fun d hd _ _ => closed d hd)
      (a e) (supports_endpoints a b heX).1 (a f) (supports_endpoints a b hf).1
    have hfa := h.mp (supports_endpoints a b heY).1
    have hh : f ∈ incident a b D (a f) := mem_filter.mpr ⟨hXD hf, Or.inl rfl⟩
    rw [← saturated_incidence a b hY.2.1 hD hYD hfa] at hh
    exact (mem_filter.mp hh).1
  exact Subset.antisymm (contained hC hC' hsub hsub' he he')
    (contained hC' hC hsub' hsub he' he)

#print axioms exists_circuit_containing
#print axioms circuit_unique_of_mem_regular


/-- Circuits in distinct members cannot coincide in an exact cubic double
cover, since the third edge at any shared turn must still be covered. -/
private theorem circuit_unique_cover_member {I : Type} [Fintype I] [DecidableEq I]
    (D : I → Finset E) (hD : ∀ i, regular a b (D i))
    (cubic : ∀ v, (incident a b Finset.univ v).card = 3)
    (cover : ∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2)
    {C : Finset E} (circuitC : circuit a b C) {i j : I}
    (hi : C ⊆ D i) (hj : C ⊆ D j) : i = j := by
  classical
  by_contra hne
  obtain ⟨e, he⟩ := circuitC.1
  let v := a e
  let A := incident a b C v
  let T := incident a b Finset.univ v
  have hv := (supports_endpoints a b he).1
  have ha : A.card = 2 := by
    have hn : 0 < A.card := card_pos.mpr hv
    rcases circuitC.2.1 v with h | h
    · change A.card = 0 at h
      omega
    · exact h
  have hiA : incident a b (D i) v = A :=
    (saturated_incidence a b circuitC.2.1 (hD i) hi hv).symm
  have hjA : incident a b (D j) v = A :=
    (saturated_incidence a b circuitC.2.1 (hD j) hj hv).symm
  have ht := cubic v
  change T.card = 3 at ht
  have hst : A ⊂ T := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨incident_mono a b (subset_univ _) v, ?_⟩
    intro h
    rw [h] at ha
    omega
  obtain ⟨g, hgT, hgA⟩ := exists_of_ssubset hst
  have hgV := (mem_filter.mp hgT).2
  have hgi : g ∉ D i := by
    intro h
    apply hgA
    rw [← hiA]
    exact mem_filter.mpr ⟨h, hgV⟩
  have hgj : g ∉ D j := by
    intro h
    apply hgA
    rw [← hjA]
    exact mem_filter.mpr ⟨h, hgV⟩
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (univ.filter fun i => g ∈ D i).card by rw [cover]; decide)
  have hgk := (mem_filter.mp hk).2
  have hki : k ≠ i := by intro h; exact hgi (h ▸ hgk)
  have hkj : k ≠ j := by intro h; exact hgj (h ▸ hgk)
  let B := incident a b (D k) v
  have hb : B.card = 2 := by
    have hn : 0 < B.card := card_pos.mpr ⟨g, mem_filter.mpr ⟨hgk, hgV⟩⟩
    rcases hD k v with h | h
    · change B.card = 0 at h
      omega
    · exact h
  have hinter : (A ∩ B).Nonempty := by
    have hle : (A ∪ B).card ≤ T.card := card_le_card <|
      union_subset (incident_mono a b (subset_univ _) v) (incident_mono a b (subset_univ _) v)
    have eq := card_union_add_card_inter A B
    exact card_pos.mp (by omega)
  obtain ⟨f, hf⟩ := hinter
  have hfC := (mem_filter.mp (mem_inter.mp hf).1).1
  have hfK := (mem_filter.mp (mem_inter.mp hf).2).1
  let J := univ.filter fun l : I => f ∈ D l
  have hs : ({i, j, k} : Finset I) ⊆ J := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp [J, hi hfC, hj hfC, hfK]
  have hc3 : ({i, j, k} : Finset I).card = 3 := by simp [hne, hki.symm, hkj.symm]
  have hle := card_le_card hs
  have hJ : J.card = 2 := cover f
  omega

theorem indexed_regular_cover_to_circuit_set {I : Type} [Fintype I] [DecidableEq I]
    (D : I → Finset E) (hD : ∀ i, regular a b (D i))
    (cubic : ∀ v, (incident a b Finset.univ v).card = 3)
    (cover : ∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) :
    ∃ F : Finset (Finset E), (∀ C ∈ F, circuit a b C) ∧
      (∀ e : E, (F.filter fun C => e ∈ C).card = 2) ∧
      ∀ C : Finset E, (∃ i, C ⊆ D i) → circuit a b C → C ∈ F := by
  classical
  let F : Finset (Finset E) := univ.filter fun C => circuit a b C ∧ ∃ i, C ⊆ D i
  refine ⟨F, fun C h => (mem_filter.mp h).2.1, ?_, ?_⟩
  · intro e
    let I' := univ.filter fun i => e ∈ D i
    have ex (i : I) (hi : i ∈ I') :
        ∃ C : Finset E, C ⊆ D i ∧ e ∈ C ∧ circuit a b C :=
      exists_circuit_containing a b (hD i) (mem_filter.mp hi).2
    have cardEq : I'.card = (F.filter fun C => e ∈ C).card := by
      apply card_bij (fun i hi => Classical.choose (ex i hi))
      · intro i hi
        obtain ⟨hsub, he, hcir⟩ := Classical.choose_spec (ex i hi)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcir, i, hsub⟩, he⟩
      · intro i hi j hj h
        obtain ⟨hsub, _, hcir⟩ := Classical.choose_spec (ex i hi)
        have hsub' := (Classical.choose_spec (ex j hj)).1
        rw [← h] at hsub'
        exact circuit_unique_cover_member a b D hD cubic cover hcir hsub hsub'
      · intro C hC
        have he := (mem_filter.mp hC).2
        obtain ⟨hcir, i, hsub⟩ := (mem_filter.mp (mem_filter.mp hC).1).2
        have hi : i ∈ I' := mem_filter.mpr ⟨mem_univ _, hsub he⟩
        obtain ⟨hsub', he', hcir'⟩ := Classical.choose_spec (ex i hi)
        exact ⟨i, hi, circuit_unique_of_mem_regular a b hcir' hcir (hD i) hsub' hsub he' he⟩
    rw [← cardEq]
    exact cover e
  · intro C hsub hcir
    exact mem_filter.mpr ⟨mem_univ _, hcir, hsub⟩

#print axioms indexed_regular_cover_to_circuit_set


/-- The prescribed-subgraph conjecture holds for every properly
three-edge-colored finite loopless cubic multigraph. The statement uses
the exact degree sum, connected-circuit predicate and set-valued cover
from the frozen target. -/
theorem prescribed_cover_of_three_coloring
    (loopless : ∀ e, a e ≠ b e)
    (color : E → Fin 3)
    (proper : ∀ v (c : Fin 3), ∃! e, (a e = v ∨ b e = v) ∧ color e = c)
    (cubic : ∀ v, (∑ e ∈ (Finset.univ : Finset E),
      ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))) = 3)
    (S : Finset E)
    (hS : ∀ v, (∑ e ∈ S, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))) = 0 ∨
      (∑ e ∈ S, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))) = 2) :
    let degree := fun (D : Finset E) (v : V) =>
      ∑ e ∈ D, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))
    let connected := fun (A : Set V) (D : Finset E) =>
      ∀ U : Set V, (∀ e ∈ D, a e ∈ A → b e ∈ A → (a e ∈ U ↔ b e ∈ U)) →
        ∀ v ∈ A, ∀ w ∈ A, (v ∈ U ↔ w ∈ U)
    let regular := fun D : Finset E => ∀ v, degree D v = 0 ∨ degree D v = 2
    let cycle := fun D : Finset E =>
      D.Nonempty ∧ regular D ∧ connected {v | degree D v ≠ 0} D
    ∃ cover : Finset (Finset E), (∀ C ∈ cover, cycle C) ∧
      (∀ e : E, (cover.filter fun C => e ∈ C).card = 2) ∧
      ∀ C : Finset E, C ⊆ S → cycle C → C ∈ cover := by
  classical
  have cub : ∀ v, incidenceDegree a b Finset.univ v = 3 := by
    intro v
    have h := cubic v
    rw [degree_eq_card a b _ _ loopless] at h
    exact h
  have reg : coverCycle a b S := by
    intro v
    have h := hS v
    rw [degree_eq_card a b _ _ loopless] at h
    exact h
  obtain ⟨D,hD,hCov,hDS⟩ := prescribe_in_three_edge_colored_graph a b color cub proper S reg
  obtain ⟨F,hF,hFC,hInc⟩ := indexed_regular_cover_to_circuit_set a b D hD cub hCov
  have same (C : Finset E) :
      circuit a b C ↔
      C.Nonempty ∧ (∀ v, (∑ e ∈ C, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))) = 0 ∨
      (∑ e ∈ C, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))) = 2) ∧
      connected a b {v | (∑ e ∈ C, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))) ≠ 0} C := by
    have hset : support a b C = {v | (∑ e ∈ C, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))) ≠ 0} := by
      ext v
      change (incident a b C v).Nonempty ↔ (∑ e ∈ C, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))) ≠ 0
      rw [degree_eq_card a b _ _ loopless]
      exact card_pos.symm.trans Nat.pos_iff_ne_zero
    unfold circuit regular
    rw [hset]
    simp only [degree_eq_card a b _ _ loopless]
  refine ⟨F, ?_, hFC, ?_⟩
  · intro C hc
    exact (same C).mp (hF C hc)
  · intro C hCS hC
    exact hInc C ⟨0,hCS.trans hDS⟩ ((same C).mpr hC)

#print axioms prescribed_cover_of_three_coloring

end Prescribed
