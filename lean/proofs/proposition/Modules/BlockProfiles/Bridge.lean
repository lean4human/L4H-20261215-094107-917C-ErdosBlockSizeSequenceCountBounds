import Target
import BlockProfiles.Lower.Basic
import BlockProfiles.Upper.Design

namespace BlockProfiles

private theorem mem_profiles {n : ℕ} {xs : List ℕ} :
    xs ∈ Erdos732Target.profiles n ↔
      ∃ blocks : Finset (Finset (Fin n)), Erdos732Target.IsDesign blocks ∧
        (blocks.val.map Finset.card).sort (· ≤ ·) = xs := by
  classical
  simp [Erdos732Target.profiles, Finset.mem_image, Finset.mem_filter]

private theorem block_injective {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}
    (design : ErdosProblems.P732.PairwiseBalancedDesign α m) :
    Function.Injective design.block := by
  intro i j hij
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (design.block_card_ge_two i)
  obtain ⟨k, _, unique⟩ := design.pair_unique hab
  exact (unique i ⟨ha, hb⟩).trans (unique j ⟨hij ▸ ha, hij ▸ hb⟩).symm

private theorem lower_mem_profiles {n : ℕ} {xs : List ℕ}
    (compatible : ErdosProblems.P732.BlockCompatibleSequence n xs) :
    (xs : Multiset ℕ).sort (· ≤ ·) ∈ Erdos732Target.profiles n := by
  classical
  obtain ⟨α, hFintype, hDecidableEq, hcard, design, hsizes⟩ := compatible.2
  let _ := hFintype
  let _ := hDecidableEq
  let relabel := Fintype.equivFinOfCardEq hcard
  let embedding : Fin xs.length ↪ Finset (Fin n) :=
    ⟨fun i => (design.block i).map relabel.toEmbedding,
      fun _ _ eq => block_injective design (Finset.map_injective _ eq)⟩
  let blocks := Finset.univ.map embedding
  have mem_blocks {block : Finset (Fin n)} : block ∈ blocks ↔ ∃ i, embedding i = block := by
    simp [blocks, Finset.mem_map]
  have mem_embedding (i : Fin xs.length) (x : Fin n) :
      x ∈ embedding i ↔ relabel.symm x ∈ design.block i := by
    change x ∈ (design.block i).map relabel.toEmbedding ↔ _
    simp
  refine mem_profiles.mpr ⟨blocks, ⟨?_, ?_⟩, ?_⟩
  · intro block hb
    obtain ⟨i, rfl⟩ := mem_blocks.mp hb
    change 2 ≤ ((design.block i).map relabel.toEmbedding).card
    simpa using design.block_card_ge_two i
  · intro x y hxy
    obtain ⟨i, hi, unique⟩ := design.pair_unique (relabel.symm.injective.ne hxy)
    refine ⟨embedding i, ⟨mem_blocks.mpr ⟨i, rfl⟩,
      (mem_embedding i x).mpr hi.1, (mem_embedding i y).mpr hi.2⟩, ?_⟩
    intro block hb
    obtain ⟨j, rfl⟩ := mem_blocks.mp hb.1
    exact congrArg embedding (unique j ⟨(mem_embedding j x).mp hb.2.1,
      (mem_embedding j y).mp hb.2.2⟩)
  · congr 1
    change ((Finset.univ.map embedding).val.map Finset.card) = (xs : Multiset ℕ)
    rw [Finset.map_val, Multiset.map_map, Fin.univ_val_map]
    have sizes : Finset.card ∘ embedding = xs.get := by
      funext i
      change ((design.block i).map relabel.toEmbedding).card = xs.get i
      simpa using hsizes i
    rw [sizes, List.ofFn_get]

theorem lower_count_le (n : ℕ) :
    {xs : List ℕ | ErdosProblems.P732.BlockCompatibleSequence n xs}.ncard ≤
      (Erdos732Target.profiles n).card := by
  classical
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun (xs : List ℕ) => (xs : Multiset ℕ).sort (· ≤ ·))
  · intro xs hx
    exact lower_mem_profiles hx
  · intro xs hx ys hy heq
    apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
    · exact List.pairwise_iff_get.mpr fun i j hij => hx.1.1 i j hij.le
    · exact List.pairwise_iff_get.mpr fun i j hij => hy.1.1 i j hij.le
    · apply Multiset.coe_eq_coe.mp
      change (xs : Multiset ℕ).sort (· ≤ ·) = (ys : Multiset ℕ).sort (· ≤ ·) at heq
      rw [← Multiset.sort_eq (xs : Multiset ℕ) (· ≤ ·), heq, Multiset.sort_eq]

private theorem upper_compatible {n : ℕ} {xs : List ℕ}
    (hxs : xs ∈ Erdos732Target.profiles n) :
    Erdos732Upper.BlockCompatible n (xs : Multiset ℕ) := by
  classical
  obtain ⟨blocks, design, rfl⟩ := mem_profiles.mp hxs
  let indexed : Erdos732Upper.PairwiseBalancedDesign (Fin n) :=
    { Block := ↥blocks
      blockFintype := inferInstance
      block := Subtype.val
      two_le_card := fun b => design.1 b.1 b.2
      pair_unique := fun {x y} hxy => by
        obtain ⟨b, hb, unique⟩ := design.2 x y hxy
        refine ⟨⟨b, hb.1⟩, ⟨hb.2.1, hb.2.2⟩, ?_⟩
        intro candidate hc
        exact Subtype.ext (unique candidate.1 ⟨candidate.2, hc.1, hc.2⟩) }
  refine ⟨indexed, ?_⟩
  rw [Multiset.sort_eq]
  change blocks.val.attach.map (fun b => b.1.card) = blocks.val.map Finset.card
  exact Multiset.attach_map_val' _ _

theorem upper_count_le (n : ℕ)
    (finite : {sizes : Multiset ℕ | Erdos732Upper.BlockCompatible n sizes}.Finite) :
    (Erdos732Target.profiles n).card ≤
      {sizes : Multiset ℕ | Erdos732Upper.BlockCompatible n sizes}.ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun (xs : List ℕ) => (xs : Multiset ℕ))
    (fun _ hx => upper_compatible hx) ?_ finite
  intro xs hx ys hy eq
  obtain ⟨blocks, _, rfl⟩ := mem_profiles.mp hx
  obtain ⟨others, _, rfl⟩ := mem_profiles.mp hy
  simpa only [Multiset.sort_eq] using
    congrArg (fun s : Multiset ℕ => s.sort (· ≤ ·)) eq

end BlockProfiles
