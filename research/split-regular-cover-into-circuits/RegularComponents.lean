import Target
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators

namespace Prescribed

variable {V E : Type} [DecidableEq V]
variable (a b : E → V)

def incident (D : Finset E) (v : V) : Finset E :=
  D.filter fun e => a e = v ∨ b e = v

def support (D : Finset E) : Set V :=
  {v | (incident a b D v).Nonempty}

def regular (D : Finset E) : Prop :=
  ∀ v, (incident a b D v).card = 0 ∨ (incident a b D v).card = 2

def connected (A : Set V) (D : Finset E) : Prop :=
  ∀ U : Set V, (∀ e ∈ D, a e ∈ A → b e ∈ A → (a e ∈ U ↔ b e ∈ U)) →
    ∀ v ∈ A, ∀ w ∈ A, (v ∈ U ↔ w ∈ U)

def circuit (D : Finset E) : Prop :=
  D.Nonempty ∧ regular a b D ∧ connected a b (support a b D) D

theorem degree_eq_card (D : Finset E) (v : V) (hl : ∀ e, a e ≠ b e) :
    (∑ e ∈ D, ((if a e = v then 1 else 0 : ℕ) +
                (if b e = v then 1 else 0))) = (incident a b D v).card := by
  unfold incident
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases ha : a e = v <;> by_cases hb : b e = v <;> simp_all
  exact hl e (ha.trans hb.symm)

theorem incident_mono {C D : Finset E} (hs : C ⊆ D) (v : V) :
    incident a b C v ⊆ incident a b D v :=
  Finset.filter_subset_filter _ hs

theorem supports_endpoints {D : Finset E} {e : E} (he : e ∈ D) :
    a e ∈ support a b D ∧ b e ∈ support a b D := by
  exact ⟨⟨e, Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩⟩,
         ⟨e, Finset.mem_filter.mpr ⟨he, Or.inr rfl⟩⟩⟩

theorem saturated_incidence {C D : Finset E}
    (hC : regular a b C) (hD : regular a b D) (hs : C ⊆ D)
    {v : V} (hv : v ∈ support a b C) :
    incident a b C v = incident a b D v := by
  have hm := incident_mono a b hs v
  have hc := Finset.card_pos.mpr hv
  have hDc : (incident a b C v).card ≤ (incident a b D v).card :=
    Finset.card_le_card hm
  apply Finset.eq_of_subset_of_card_le hm
  rcases hC v with hc0 | hc2 <;> rcases hD v with hd0 | hd2 <;> omega

theorem closed_support {C D : Finset E}
    (hC : regular a b C) (hD : regular a b D) (hs : C ⊆ D)
    {e : E} (he : e ∈ D) :
    a e ∈ support a b C ↔ b e ∈ support a b C := by
  constructor
  · intro ha
    have hi : e ∈ incident a b D (a e) := Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩
    rw [← saturated_incidence a b hC hD hs ha] at hi
    exact (supports_endpoints a b (Finset.mem_filter.mp hi).1).2
  · intro hb
    have hi : e ∈ incident a b D (b e) := Finset.mem_filter.mpr ⟨he, Or.inr rfl⟩
    rw [← saturated_incidence a b hC hD hs hb] at hi
    exact (supports_endpoints a b (Finset.mem_filter.mp hi).1).1

theorem circuit_eq_of_subset_regular_connected {C D : Finset E}
    (hC : circuit a b C) (hD : regular a b D)
    (hcon : connected a b (support a b D) D) (hs : C ⊆ D) :
    C = D := by
  apply Finset.Subset.antisymm hs
  obtain ⟨c, hc⟩ := hC.1
  intro e he
  have haC := (supports_endpoints a b hc).1
  have haD := (supports_endpoints a b (hs hc)).1
  have heD := (supports_endpoints a b he).1
  have h := hcon (support a b C)
    (fun f hf _ _ => closed_support a b hC.2.1 hD hs hf) (a c) haD (a e) heD
  have heC := h.mp haC
  have hi : e ∈ incident a b D (a e) := Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩
  rw [← saturated_incidence a b hC.2.1 hD hs heC] at hi
  exact (Finset.mem_filter.mp hi).1

variable [Fintype E] [DecidableEq E]

theorem indexed_regular_cover_injective {I : Type} [Fintype I] [DecidableEq I]
    (F : I → Finset E)
    (hne : ∀ i, (F i).Nonempty)
    (hreg : ∀ i, regular a b (F i))
    (hcubic : ∀ v, (incident a b Finset.univ v).card = 3)
    (hcover : ∀ e, (Finset.univ.filter fun i => e ∈ F i).card = 2) :
    Function.Injective F := by
  classical
  intro i j eq
  by_contra hij
  obtain ⟨e, he⟩ := hne i
  let v := a e
  let A := incident a b (F i) v
  let T := incident a b Finset.univ v
  have ha : A.card = 2 := by
    have hm : e ∈ A := Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩
    rcases hreg i v with h0 | h2
    · have := Finset.card_pos.mpr ⟨e, hm⟩
      change A.card = 0 at h0
      omega
    · exact h2
  have ht : T.card = 3 := hcubic v
  have hs : A ⊆ T := incident_mono a b (Finset.subset_univ _) v
  have hst : A ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hs, by
    intro h
    rw [h] at ha
    omega⟩
  obtain ⟨g, hgT, hgA⟩ := Finset.exists_of_ssubset hst
  have hg_not : g ∉ F i := by
    intro hg
    exact hgA (Finset.mem_filter.mpr ⟨hg, (Finset.mem_filter.mp hgT).2⟩)
  let K := Finset.univ.filter fun k : I => g ∈ F k
  have hK : K.card = 2 := hcover g
  have hkne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k, hk⟩ := hkne
  have hgk : g ∈ F k := (Finset.mem_filter.mp hk).2
  have hki : k ≠ i := fun h => hg_not (h ▸ hgk)
  have hkj : k ≠ j := by
    intro h
    apply hg_not
    rw [eq, ← h]
    exact hgk
  let B := incident a b (F k) v
  have hgb : g ∈ B := Finset.mem_filter.mpr ⟨hgk, (Finset.mem_filter.mp hgT).2⟩
  have hb : B.card = 2 := by
    rcases hreg k v with h0 | h2
    · have := Finset.card_pos.mpr ⟨g, hgb⟩
      change B.card = 0 at h0
      omega
    · exact h2
  have hbt : B ⊆ T := incident_mono a b (Finset.subset_univ _) v
  have hnonempty : (A ∩ B).Nonempty := by
    have hu : A ∪ B ⊆ T := Finset.union_subset hs hbt
    have hbound := Finset.card_le_card hu
    have hsum := Finset.card_union_add_card_inter A B
    apply Finset.card_pos.mp
    omega
  obtain ⟨f, hf⟩ := hnonempty
  have hfi : f ∈ F i :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hf).1).1
  have hfj : f ∈ F j := eq ▸ hfi
  have hfk : f ∈ F k :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).1
  let J := Finset.univ.filter fun l : I => f ∈ F l
  have hJ : J.card = 2 := hcover f
  have hThree : ({i, j, k} : Finset I) ⊆ J := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp_all [J]
  have hcard := Finset.card_le_card hThree
  have hThreeCard : ({i, j, k} : Finset I).card = 3 := by
    simp [hij, Ne.symm hki, Ne.symm hkj]
  omega

end Prescribed

#print axioms Prescribed.degree_eq_card
#print axioms Prescribed.circuit_eq_of_subset_regular_connected

#print axioms Prescribed.indexed_regular_cover_injective
