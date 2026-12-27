/-
Copyright 2026 洪浩淼 (Hong Haomiao). Formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 596 — Countable Ramsey Escape for $(C_4, C_6)$

Formalization by **Gemini Neon** of `Erdos596.erdos_596.variants.C4_free_countable_escape` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/596.lean`,
commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

We prove Erdős–Hajnal's theorem: every $C_4$-free graph $H$ (of arbitrary cardinality) admits a
strict linear ordering in which every vertex has at most countably many earlier neighbors.
Assigning distinct natural-number colors to the backward edges of each vertex partitions $H$
into countably many acyclic subgraphs (forests), each of which is $C_6$-free.
-/

@[expose] public section

namespace SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` is a partition of the edges
of `H`: the colour classes cover `H` (`H = ⨆ i, c i`) and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- The **countable Ramsey escape property** for the pair $(G_1, G_2)$: every $G_1$-free
graph `H` on a `Type`-valued vertex type has a countable edge-colouring in which every
colour class is $G_2$-free. -/
def HasCountableRamseyEscape {U₁ U₂ : Type*}
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) : Prop :=
  ∀ (W : Type) (H : SimpleGraph W),
    G₁.Free H →
    ∃ (d : ℕ → SimpleGraph W),
      H.IsEdgeColouring d ∧ ∀ j, G₂.Free (d j)

end SimpleGraph

open SimpleGraph Cardinal

namespace Erdos596

/-! ### Part 1: Common-Neighbor Uniqueness in $C_4$-Free Graphs -/

private def HasUniqueCommonNeighbor {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ x y u v : W, x ≠ y → H.Adj x u → H.Adj y u → H.Adj x v → H.Adj y v → u = v

private lemma hasUniqueCommonNeighbor_of_c4_free {W : Type*} {H : SimpleGraph W}
    (hfree : (cycleGraph 4).Free H) : HasUniqueCommonNeighbor H := by
  intro x y u v hxy hxu hyu hxv hyv
  by_contra huv
  have hxne_u : x ≠ u := H.ne_of_adj hxu
  have hxne_v : x ≠ v := H.ne_of_adj hxv
  have hyne_u : y ≠ u := H.ne_of_adj hyu
  have hyne_v : y ≠ v := H.ne_of_adj hyv
  let f : Fin 4 → W := ![x, u, y, v]
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact (hxne_u hab).elim
    · exact (hxy hab).elim
    · exact (hxne_v hab).elim
    · exact (hxne_u hab.symm).elim
    · exact (hyne_u hab.symm).elim
    · exact (huv hab).elim
    · exact (hxy hab.symm).elim
    · exact (hyne_u hab).elim
    · exact (hyne_v hab).elim
    · exact (hxne_v hab.symm).elim
    · exact (huv hab.symm).elim
    · exact (hyne_v hab.symm).elim
  have hhom : ∀ {a b : Fin 4}, (cycleGraph 4).Adj a b → H.Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact hxu
    · exact absurd hab (by decide)
    · exact hxv
    · exact hxu.symm
    · exact absurd hab (by decide)
    · exact hyu.symm
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact hyu
    · exact absurd hab (by decide)
    · exact hyv
    · exact hxv.symm
    · exact absurd hab (by decide)
    · exact hyv.symm
    · exact absurd hab (by decide)
  exact hfree ⟨⟨⟨f, hhom⟩, hinj⟩⟩

/-! ### Part 2: Common-Neighbor Closure and Cardinality Bounds -/

private def cnStep {W : Type*} (H : SimpleGraph W) (A : Set W) : Set W :=
  A ∪ {w : W | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ H.Adj x w ∧ H.Adj y w}

private def cnClosure {W : Type*} (H : SimpleGraph W) (A : Set W) : Set W :=
  ⋃ n : ℕ, (cnStep H)^[n] A

private lemma subset_cnStep {W : Type*} (H : SimpleGraph W) (A : Set W) :
    A ⊆ cnStep H A := Set.subset_union_left

private lemma cnStep_mono {W : Type*} (H : SimpleGraph W) {A B : Set W} (h : A ⊆ B) :
    cnStep H A ⊆ cnStep H B := by
  intro w hw
  rcases hw with hw | ⟨x, hx, y, hy, hxy, hxw, hyw⟩
  · exact Or.inl (h hw)
  · exact Or.inr ⟨x, h hx, y, h hy, hxy, hxw, hyw⟩

private lemma cnStep_iterate_mono {W : Type*} (H : SimpleGraph W) (A : Set W) {m n : ℕ}
    (hmn : m ≤ n) : (cnStep H)^[m] A ⊆ (cnStep H)^[n] A := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_cnStep H _)

private lemma subset_cnClosure {W : Type*} (H : SimpleGraph W) (A : Set W) :
    A ⊆ cnClosure H A :=
  Set.subset_iUnion_of_subset 0 (by simp)

private lemma cnClosure_mono {W : Type*} (H : SimpleGraph W) {A B : Set W} (h : A ⊆ B) :
    cnClosure H A ⊆ cnClosure H B := by
  refine Set.iUnion_mono (fun n => ?_)
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using cnStep_mono H ih

private lemma cnClosure_closed {W : Type*} (H : SimpleGraph W) (A : Set W)
    {x y w : W} (hx : x ∈ cnClosure H A) (hy : y ∈ cnClosure H A)
    (hxy : x ≠ y) (hxw : H.Adj x w) (hyw : H.Adj y w) :
    w ∈ cnClosure H A := by
  rw [cnClosure, Set.mem_iUnion] at hx hy ⊢
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨max m n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  right
  exact ⟨x, cnStep_iterate_mono H A (le_max_left m n) hm,
         y, cnStep_iterate_mono H A (le_max_right m n) hn, hxy, hxw, hyw⟩

private lemma mk_cnStep_le {W : Type} {H : SimpleGraph W}
    (hcn : HasUniqueCommonNeighbor H) (A : Set W) :
    #(cnStep H A) ≤ max #A ℵ₀ := by
  classical
  let B : Set W := {w : W | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ H.Adj x w ∧ H.Adj y w}
  have hB : #B ≤ #(A ×ˢ A) := by
    let f : {w // w ∈ B} → {p : W × W // p ∈ A ×ˢ A} := fun w =>
      let x := w.2.choose
      let hx := w.2.choose_spec.1
      let y := w.2.choose_spec.2.choose
      let hy := w.2.choose_spec.2.choose_spec.1
      ⟨(x, y), ⟨hx, hy⟩⟩
    have hf : Function.Injective f := by
      intro w₁ w₂ heq
      have hpair := congrArg Subtype.val heq
      have hx_eq : w₁.2.choose = w₂.2.choose := congrArg Prod.fst hpair
      have hy_eq : w₁.2.choose_spec.2.choose = w₂.2.choose_spec.2.choose := congrArg Prod.snd hpair
      have h1 := w₁.2.choose_spec.2.choose_spec.2
      have h2 := w₂.2.choose_spec.2.choose_spec.2
      exact Subtype.ext (hcn _ _ w₁.1 w₂.1 h1.1 h1.2.1 h1.2.2 (hx_eq ▸ h2.2.1) (hy_eq ▸ h2.2.2))
    exact Cardinal.mk_le_of_injective hf
  have hprod : #(A ×ˢ A) ≤ max #A ℵ₀ := by
    rw [Cardinal.mk_setProd]
    calc #A * #A ≤ max #A ℵ₀ * max #A ℵ₀ :=
          mul_le_mul' (le_max_left _ _) (le_max_left _ _)
      _ = max #A ℵ₀ := Cardinal.mul_eq_self (le_max_right _ _)
  calc #(cnStep H A) ≤ #A + #B := Cardinal.mk_union_le A B
    _ ≤ max #A ℵ₀ + max #A ℵ₀ := add_le_add (le_max_left _ _) (hB.trans hprod)
    _ = max #A ℵ₀ := Cardinal.add_eq_self (le_max_right _ _)

private lemma mk_cnClosure_lt {W : Type} {H : SimpleGraph W}
    (hcn : HasUniqueCommonNeighbor H) {κ : Cardinal.{0}} (hκ : ℵ₀ < κ)
    {A : Set W} (hA : #A < κ) :
    #(cnClosure H A) < κ := by
  let μ : Cardinal.{0} := max #A ℵ₀
  have hμ_lt : μ < κ := max_lt hA hκ
  have hstep : ∀ n : ℕ, #((cnStep H)^[n] A) ≤ μ := by
    intro n
    induction n with
    | zero => simp [μ]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc #(cnStep H ((cnStep H)^[n] A)) ≤ max #((cnStep H)^[n] A) ℵ₀ :=
            mk_cnStep_le hcn _
        _ ≤ max μ ℵ₀ := max_le_max_right ℵ₀ ih
        _ = μ := max_eq_left (le_max_right #A ℵ₀)
  have hunion : #(cnClosure H A) ≤ μ := by
    calc #(cnClosure H A) = #(⋃ n : ℕ, (cnStep H)^[n] A) := rfl
      _ ≤ #ℕ * ⨆ n : ℕ, #((cnStep H)^[n] A) := Cardinal.mk_iUnion_le _
      _ ≤ ℵ₀ * μ := by
            rw [Cardinal.mk_nat]
            exact mul_le_mul_of_nonneg_left (ciSup_le hstep) zero_le
      _ ≤ μ * μ := mul_le_mul_of_nonneg_right (le_max_right #A ℵ₀) zero_le
      _ = μ := Cardinal.mul_eq_self (le_max_right #A ℵ₀)
  exact lt_of_le_of_lt hunion hμ_lt

/-! ### Part 3: Existence of a Countable-Back-Degree Strict Total Order -/

private lemma exists_countable_back_order_aux :
    ∀ κ : Cardinal.{0}, ∀ (W : Type) (H : SimpleGraph W),
      #W = κ → HasUniqueCommonNeighbor H →
      ∃ r : W → W → Prop, IsStrictTotalOrder W r ∧ ∀ v : W, {u : W | r u v ∧ H.Adj u v}.Countable := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro W H hW hcn
    by_cases hκ : κ ≤ ℵ₀
    · -- Base case: W is countable
      have : Countable W := Cardinal.mk_le_aleph0_iff.mp (hW.symm ▸ hκ)
      exact ⟨WellOrderingRel, inferInstance, fun _ => Set.to_countable _⟩
    · -- Inductive step: κ > ℵ₀
      push Not at hκ
      have he_nonempty : Nonempty (κ.ord.ToType ≃ W) :=
        Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord, hW])
      obtain ⟨e⟩ := he_nonempty
      let r0 : W → W → Prop := fun a b => e.symm a < e.symm b
      have hr0_wf : WellFounded r0 := InvImage.wf e.symm wellFounded_lt
      have hr0_irrefl : ∀ a, ¬ r0 a a := fun a => lt_irrefl (e.symm a)
      have hr0_trans : ∀ a b c, r0 a b → r0 b c → r0 a c := fun _ _ _ h1 h2 => lt_trans h1 h2
      have hr0_trich : ∀ a b, ¬ r0 a b → ¬ r0 b a → a = b := fun a b h1 h2 =>
        e.symm.injective (by
          rcases lt_trichotomy (e.symm a) (e.symm b) with h | h | h
          · exact (h1 h).elim
          · exact h
          · exact (h2 h).elim)
      let M : W → Set W := fun α => cnClosure H {β : W | r0 β α}
      have hM_mono : ∀ {α β : W}, r0 α β ∨ α = β → M α ⊆ M β := by
        intro α β h
        rcases h with hlt | rfl
        · exact cnClosure_mono H (fun _ hγ => hr0_trans _ _ _ hγ hlt)
        · exact Set.Subset.rfl
      have hseg_card : ∀ α : W, #{β : W | r0 β α} < κ := by
        intro α
        have heq_seg : #{β : W | r0 β α} = #{γ : κ.ord.ToType // γ < e.symm α} := by
          refine Cardinal.mk_congr
            { toFun := fun x => ⟨e.symm x.1, x.2⟩
              invFun := fun y => ⟨e y.1, by change e.symm (e y.1) < e.symm α; rw [e.symm_apply_apply]; exact y.2⟩
              left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
              right_inv := fun y => Subtype.ext (e.symm_apply_apply y.1) }
        rw [heq_seg]
        have hlt_ord : Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) (e.symm α) < κ.ord := by
          calc Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) (e.symm α)
              < Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) :=
                Ordinal.typein_lt_type _ (e.symm α)
            _ = κ.ord := Ordinal.type_toType κ.ord
        have hcard : (Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) (e.symm α)).card < κ :=
          Cardinal.lt_ord.mp hlt_ord
        simpa [Ordinal.card_typein] using hcard
      have hM_card : ∀ α : W, #(M α) < κ := fun α =>
        mk_cnClosure_lt hcn hκ (hseg_card α)
      have hM_cover : ∀ w : W, ∃ α : W, w ∈ M α := by
        intro w
        have hno_top : ∃ α : W, r0 w α := by
          by_contra h
          push Not at h
          have huniv : ({γ : W | r0 γ w} ∪ {w} : Set W) = Set.univ := by
            ext γ
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
            by_cases hγw : r0 γ w
            · exact Or.inl hγw
            · exact Or.inr (hr0_trich γ w hγw (h γ))
          have hκ_le : κ ≤ #{γ : W | r0 γ w} + 1 := by
            calc κ = #W := hW.symm
              _ = #(Set.univ : Set W) := (Cardinal.mk_univ).symm
              _ = #({γ : W | r0 γ w} ∪ {w} : Set W) := by rw [huniv]
              _ ≤ #{γ : W | r0 γ w} + #({w} : Set W) := Cardinal.mk_union_le _ _
              _ = #{γ : W | r0 γ w} + 1 := by simp
          have h1_lt : (1 : Cardinal.{0}) < κ := lt_trans (by norm_num) hκ
          have hsum_lt : #{γ : W | r0 γ w} + 1 < κ :=
            Cardinal.add_lt_of_lt (le_of_lt hκ) (hseg_card w) h1_lt
          exact not_lt_of_ge hκ_le hsum_lt
        obtain ⟨α, hwα⟩ := hno_top
        exact ⟨α, subset_cnClosure H _ hwα⟩
      let rank : W → W := fun w =>
        hr0_wf.min {α : W | w ∈ M α} (hM_cover w)
      have hrank_mem : ∀ w : W, w ∈ M (rank w) := fun w =>
        hr0_wf.min_mem {α : W | w ∈ M α} (hM_cover w)
      have hrank_min : ∀ {w β : W}, r0 β (rank w) → w ∉ M β := fun {w β} hβ hw =>
        hr0_wf.not_lt_min {α : W | w ∈ M α} hw hβ
      -- Inductive hypothesis on each layer L α := {w | rank w = α}
      have hlayer : ∀ α : W,
          ∃ rα : {w : W // rank w = α} → {w : W // rank w = α} → Prop,
            IsStrictTotalOrder {w : W // rank w = α} rα ∧
            ∀ v, {u | rα u v ∧ (H.induce {w : W | rank w = α}).Adj u v}.Countable := by
        intro α
        let L : Set W := {w : W | rank w = α}
        have hLsub : L ⊆ M α := fun w hw => hw ▸ hrank_mem w
        have hLcard : #L < κ := lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hLsub) (hM_card α)
        have hLcn : HasUniqueCommonNeighbor (H.induce L) := by
          intro x y u v hxy hxu hyu hxv hyv
          exact Subtype.ext (hcn x.1 y.1 u.1 v.1 (fun h => hxy (Subtype.ext h)) hxu hyu hxv hyv)
        exact ih #L hLcard {w : W // w ∈ L} (H.induce L) rfl hLcn
      choose rL hrL_sto hrL_cnt using hlayer
      -- Lexicographic strict total order on W
      let r : W → W → Prop := fun u v =>
        r0 (rank u) (rank v) ∨ ∃ h : rank u = rank v, rL (rank v) ⟨u, h⟩ ⟨v, rfl⟩
      have hr_irrefl : ∀ v, ¬ r v v := by
        intro v hv
        rcases hv with hlt | ⟨_, hrv⟩
        · exact hr0_irrefl _ hlt
        · exact (hrL_sto (rank v)).irrefl _ hrv
      have hrL_cast : ∀ {α β : W} (hαβ : α = β) (x y : W) (hx : rank x = α) (hy : rank y = α),
          rL α ⟨x, hx⟩ ⟨y, hy⟩ → rL β ⟨x, hx.trans hαβ⟩ ⟨y, hy.trans hαβ⟩ := by
        rintro _ _ rfl _ _ _ _ h
        exact h
      have hr_trans : ∀ a b c, r a b → r b c → r a c := by
        intro a b c hab hbc
        rcases hab with h1 | ⟨h1, hr1⟩ <;> rcases hbc with h2 | ⟨h2, hr2⟩
        · exact Or.inl (hr0_trans _ _ _ h1 h2)
        · exact Or.inl (h2 ▸ h1)
        · exact Or.inl (h1.symm ▸ h2)
        · refine Or.inr ⟨h1.trans h2, ?_⟩
          have hr1' : rL (rank c) ⟨a, h1.trans h2⟩ ⟨b, h2⟩ :=
            hrL_cast h2 a b h1 rfl hr1
          exact (hrL_sto (rank c)).trans _ _ _ hr1' hr2
      have hr_trich : ∀ a b, ¬ r a b → ¬ r b a → a = b := by
        intro a b hnab hnba
        have hrank_eq : rank a = rank b :=
          hr0_trich (rank a) (rank b)
            (fun h => hnab (Or.inl h)) (fun h => hnba (Or.inl h))
        have h1 : ¬ rL (rank b) ⟨a, hrank_eq⟩ ⟨b, rfl⟩ :=
          fun h => hnab (Or.inr ⟨hrank_eq, h⟩)
        have h2 : ¬ rL (rank b) ⟨b, rfl⟩ ⟨a, hrank_eq⟩ := fun h =>
          hnba (Or.inr ⟨hrank_eq.symm, hrL_cast hrank_eq.symm b a rfl hrank_eq h⟩)
        exact congrArg Subtype.val ((hrL_sto (rank b)).trichotomous ⟨a, hrank_eq⟩ ⟨b, rfl⟩ h1 h2)
      have hr_sto : IsStrictTotalOrder W r :=
        { irrefl := hr_irrefl
          trans := hr_trans
          trichotomous := hr_trich }
      refine ⟨r, hr_sto, fun v => ?_⟩
      -- Split earlier neighbors of v into strictly lower rank (subsingleton) and same rank (countable)
      let S_lt : Set W := {u : W | r0 (rank u) (rank v) ∧ H.Adj u v}
      let S_eq : Set W := {u : W | (∃ h : rank u = rank v, rL (rank v) ⟨u, h⟩ ⟨v, rfl⟩) ∧ H.Adj u v}
      have hsub : {u : W | r u v ∧ H.Adj u v} ⊆ S_lt ∪ S_eq := by
        intro u ⟨hruv, hadj⟩
        rcases hruv with hlt | heq
        · exact Or.inl ⟨hlt, hadj⟩
        · exact Or.inr ⟨heq, hadj⟩
      have hS_lt_sub : S_lt.Subsingleton := by
        intro u₁ ⟨h1, ha1⟩ u₂ ⟨h2, ha2⟩
        by_contra hne
        by_cases h12 : r0 (rank u₁) (rank u₂)
        · have hu₁M : u₁ ∈ M (rank u₂) := hM_mono (Or.inl h12) (hrank_mem u₁)
          have hu₂M : u₂ ∈ M (rank u₂) := hrank_mem u₂
          exact hrank_min h2 (cnClosure_closed H _ hu₁M hu₂M hne ha1 ha2)
        · have h21 : r0 (rank u₂) (rank u₁) ∨ rank u₂ = rank u₁ := by
            by_cases h21' : r0 (rank u₂) (rank u₁)
            · exact Or.inl h21'
            · exact Or.inr (hr0_trich (rank u₂) (rank u₁) h21' h12)
          have hu₁M : u₁ ∈ M (rank u₁) := hrank_mem u₁
          have hu₂M : u₂ ∈ M (rank u₁) := hM_mono h21 (hrank_mem u₂)
          exact hrank_min h1 (cnClosure_closed H _ hu₁M hu₂M hne ha1 ha2)
      have hS_eq_cnt : S_eq.Countable := by
        have himg : S_eq = Subtype.val '' {u : {w : W // rank w = rank v} |
            rL (rank v) u ⟨v, rfl⟩ ∧ (H.induce {w : W | rank w = rank v}).Adj u ⟨v, rfl⟩} := by
          ext u
          simp only [S_eq, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
          constructor
          · rintro ⟨⟨h, hr⟩, hadj⟩
            exact ⟨u, h, ⟨hr, hadj⟩, rfl⟩
          · rintro ⟨_, h, ⟨hr, hadj⟩, rfl⟩
            exact ⟨⟨h, hr⟩, hadj⟩
        rw [himg]
        exact (hrL_cnt (rank v) ⟨v, rfl⟩).image _
      exact (hS_lt_sub.countable.union hS_eq_cnt).mono hsub

/-! ### Part 4: Countable Edge-Coloring into Acyclic ($C_6$-Free) Graphs -/

private lemma exists_max_of_strictTotalOrder {W : Type*} {r : W → W → Prop}
    (hr : IsStrictTotalOrder W r) (f : Fin 6 → W) (hf : Function.Injective f) :
    ∃ m : Fin 6, ∀ k : Fin 6, k ≠ m → r (f k) (f m) := by
  have haux : ∀ (S : Finset (Fin 6)), S.Nonempty →
      ∃ m ∈ S, ∀ k ∈ S, k ≠ m → r (f k) (f m) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | @insert a S ha ih =>
      intro _
      by_cases hS : S.Nonempty
      · obtain ⟨m, hmS, hm⟩ := ih hS
        have ham : a ≠ m := fun heq => ha (heq ▸ hmS)
        by_cases hlt : r (f a) (f m)
        · refine ⟨m, Finset.mem_insert_of_mem hmS, fun k hk hkm => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hkS
          · exact hlt
          · exact hm k hkS hkm
        · have hgt : r (f m) (f a) := by
            by_contra hngt
            exact ham (hf (hr.trichotomous (f a) (f m) hlt hngt))
          refine ⟨a, Finset.mem_insert_self a S, fun k hk hka => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hkS
          · exact (hka rfl).elim
          · by_cases hkm : k = m
            · exact hkm ▸ hgt
            · exact hr.trans _ _ _ (hm k hkS hkm) hgt
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        exact ⟨a, Finset.mem_singleton_self a, fun k hk hka =>
          (hka (Finset.mem_singleton.mp hk)).elim⟩
  obtain ⟨m, _, hm⟩ := haux Finset.univ Finset.univ_nonempty
  exact ⟨m, fun k hk => hm k (Finset.mem_univ k) hk⟩

/-- Every $C_4$-free graph is a countable union of trees (Erdős–Hajnal [Er87]); trees are
acyclic, hence $C_6$-free, giving the countable Ramsey escape for $(C_4, C_6)$. -/
theorem erdos_596.variants.C4_free_countable_escape :
    HasCountableRamseyEscape (cycleGraph 4) (cycleGraph 6) := by
  classical
  intro W H hfree
  have hcn : HasUniqueCommonNeighbor H := hasUniqueCommonNeighbor_of_c4_free hfree
  obtain ⟨r, hr, hcnt⟩ := exists_countable_back_order_aux #W W H rfl hcn
  have hinj_ex : ∀ v : W, ∃ f : {u : W // r u v ∧ H.Adj u v} → ℕ, Function.Injective f := fun v =>
    (Set.countable_iff_exists_injective.mp (hcnt v))
  choose f hf using hinj_ex
  have hr_other : ∀ {u v : W}, H.Adj u v → ¬ r u v → r v u := by
    intro u v huv hnuv
    by_contra hnvu
    exact H.ne_of_adj huv (hr.trichotomous u v hnuv hnvu)
  let color : ∀ u v : W, H.Adj u v → ℕ := fun u v huv =>
    if h : r u v then f v ⟨u, h, huv⟩
    else f u ⟨v, hr_other huv h, huv.symm⟩
  have hcolor_symm : ∀ u v (huv : H.Adj u v), color u v huv = color v u huv.symm := by
    intro u v huv
    dsimp only [color]
    by_cases h : r u v
    · have hnot : ¬ r v u := fun hvu => hr.irrefl u (hr.trans u v u h hvu)
      simp only [h, hnot, ↓reduceDIte]
    · have hvu : r v u := hr_other huv h
      simp only [h, hvu, ↓reduceDIte]
  let d : ℕ → SimpleGraph W := fun j =>
    { Adj := fun u v => ∃ h : H.Adj u v, color u v h = j
      symm := ⟨fun u v ⟨h, hc⟩ => ⟨h.symm, by rw [← hcolor_symm u v h]; exact hc⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => H.loopless.irrefl u h⟩ }
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · -- H = ⨆ j, d j
    ext u v
    simp only [SimpleGraph.iSup_adj, d]
    constructor
    · intro huv
      exact ⟨color u v huv, huv, rfl⟩
    · rintro ⟨_, huv, _⟩
      exact huv
  · -- Pairwise disjointness
    intro i j hij
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, d, iff_false, not_and]
    rintro ⟨h1, hc1⟩ ⟨h2, hc2⟩
    exact hij (hc1.symm.trans hc2)
  · -- Each d j is C_6-free
    intro j ⟨φ⟩
    obtain ⟨m, hm⟩ := exists_max_of_strictTotalOrder hr φ φ.injective
    let k₁ : Fin 6 := m + 1
    let k₂ : Fin 6 := m - 1
    have hk₁_ne : k₁ ≠ m := by fin_cases m <;> decide
    have hk₂_ne : k₂ ≠ m := by fin_cases m <;> decide
    have hk₁₂_ne : k₁ ≠ k₂ := by fin_cases m <;> decide
    have hadj₁ : (cycleGraph 6).Adj k₁ m := by fin_cases m <;> decide
    have hadj₂ : (cycleGraph 6).Adj k₂ m := by fin_cases m <;> decide
    have hd₁ : (d j).Adj (φ k₁) (φ m) := φ.toHom.map_rel hadj₁
    have hd₂ : (d j).Adj (φ k₂) (φ m) := φ.toHom.map_rel hadj₂
    obtain ⟨hH₁, hc₁⟩ := hd₁
    obtain ⟨hH₂, hc₂⟩ := hd₂
    have hr₁ : r (φ k₁) (φ m) := hm k₁ hk₁_ne
    have hr₂ : r (φ k₂) (φ m) := hm k₂ hk₂_ne
    dsimp only [color] at hc₁ hc₂
    simp only [hr₁, hr₂, ↓reduceDIte] at hc₁ hc₂
    have heq_sub : (⟨φ k₁, hr₁, hH₁⟩ : {u : W // r u (φ m) ∧ H.Adj u (φ m)}) =
        ⟨φ k₂, hr₂, hH₂⟩ := hf (φ m) (hc₁.trans hc₂.symm)
    exact hk₁₂_ne (φ.injective (congrArg Subtype.val heq_sub))

end Erdos596
