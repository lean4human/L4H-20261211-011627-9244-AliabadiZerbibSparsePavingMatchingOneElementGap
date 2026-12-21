import Target

private lemma exists_linear_order_embedding {G : Type} [AddCommGroup G] [IsAddTorsionFree G]
    (S : Finset G) :
    ∃ (d : ℕ) (f : AddSubgroup.closure (S : Set G) →+ Lex (Fin d → ℤ)),
      Function.Injective f := by
  classical
  let H : AddSubgroup G := AddSubgroup.closure (S : Set G)
  have hfinH : Module.Finite ℤ H := by
    rw [Module.finite_def]
    let S' : Finset H := S.attach.image (fun x => ⟨x.1, AddSubgroup.subset_closure x.2⟩)
    refine ⟨S', ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ H := x.2
    refine AddSubgroup.closure_induction (p := fun g hg => (⟨g, hg⟩ : H) ∈ Submodule.span ℤ (S' : Set H))
      ?_ ?_ ?_ ?_ hx
    · intro g hg
      apply Submodule.subset_span
      simp only [S', Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨g, hg, rfl⟩
    · exact Submodule.zero_mem _
    · intro a b ha hb iha ihb
      exact Submodule.add_mem _ iha ihb
    · intro a ha iha
      exact Submodule.neg_mem _ iha
  have htorsH : Module.IsTorsionFree ℤ H := by
    refine ⟨fun r hr x y hxy => ?_⟩
    have hr0 : r ≠ 0 := hr.ne_zero
    apply Subtype.ext
    have hxy' : r • (x : G) = r • (y : G) := congrArg Subtype.val hxy
    have hsub : r • ((x : G) - (y : G)) = 0 := by
      rw [smul_sub, hxy', sub_self]
    have hnat : r.natAbs • ((x : G) - (y : G)) = 0 := by
      rcases Int.natAbs_eq r with h | h
      · have : (r.natAbs : ℤ) • ((x : G) - (y : G)) = 0 := by rwa [← h]
        rwa [natCast_zsmul] at this
      · have : -((r.natAbs : ℤ) • ((x : G) - (y : G))) = 0 := by
          rw [← neg_smul, ← h]
          exact hsub
        rw [neg_eq_zero, natCast_zsmul] at this
        exact this
    have hz : (x : G) - (y : G) = 0 :=
      IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute
        (Int.natAbs_ne_zero.mpr hr0) (AddCommute.all _ _) (by simpa using hnat)
    exact sub_eq_zero.mp hz
  have hfreeH : Module.Free ℤ H := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ H
  have hfinι : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ H
  let b := Module.Free.chooseBasis ℤ H
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f : H →+ Lex (Fin (Fintype.card ι) → ℤ) :=
    { toFun := fun x => toLex (fun i => b.repr x (e.symm i))
      map_zero' := by
        apply ofLex.injective
        ext i
        change b.repr 0 (e.symm i) = 0
        simp
      map_add' := fun x y => by
        apply ofLex.injective
        ext i
        change b.repr (x + y) (e.symm i) = b.repr x (e.symm i) + b.repr y (e.symm i)
        simp }
  refine ⟨Fintype.card ι, f, ?_⟩
  intro x y hxy
  apply b.repr.injective
  ext j
  have h1 : toLex (fun i => b.repr x (e.symm i)) = toLex (fun i => b.repr y (e.symm i)) := hxy
  have h2 := congrFun (congrArg ofLex h1) (e j)
  simpa using h2

private lemma sumset_card_ge_add_sub_one {d : ℕ}
    (X Y : Finset (Lex (Fin d → ℤ))) (hX : X.Nonempty) (hY : Y.Nonempty) :
    X.card + Y.card ≤ (X.biUnion (fun x => Y.image (fun y => x + y))).card + 1 := by
  classical
  let S := X.biUnion (fun x => Y.image (fun y => x + y))
  let xmin := X.min' hX
  let ymax := Y.max' hY
  have hxmin : xmin ∈ X := Finset.min'_mem X hX
  have hymax : ymax ∈ Y := Finset.max'_mem Y hY
  let A := Y.image (fun y => xmin + y)
  let B := (X.erase xmin).image (fun x => x + ymax)
  have hA_sub : A ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨xmin, hxmin, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  have hB_sub : B ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_of_mem_erase hx, Finset.mem_image.mpr ⟨ymax, hymax, rfl⟩⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rcases Finset.mem_image.mp hzA with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hzB with ⟨x, hx, hxy⟩
    have hx_mem : x ∈ X := Finset.mem_of_mem_erase hx
    have hx_ne : x ≠ xmin := Finset.ne_of_mem_erase hx
    have hxmin_lt : xmin < x := lt_of_le_of_ne (Finset.min'_le X x hx_mem) hx_ne.symm
    have hy_le : y ≤ ymax := Finset.le_max' Y y hy
    have hlt : xmin + y < x + ymax := add_lt_add_of_lt_of_le hxmin_lt hy_le
    exact (ne_of_lt hlt) hxy.symm
  have hA_card : A.card = Y.card :=
    Finset.card_image_of_injective Y (fun y1 y2 h => add_left_cancel h)
  have hB_card : B.card = X.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun x1 x2 h => add_right_cancel h),
        Finset.card_erase_of_mem hxmin]
  have hunion : (A ∪ B).card ≤ S.card := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hunion
  have hXpos : 1 ≤ X.card := Finset.Nonempty.card_pos hX
  change X.card + Y.card ≤ S.card + 1
  omega

private lemma sumset_card_ge_add_of_subset {d : ℕ}
    (X Y : Finset (Lex (Fin d → ℤ))) (hX : X.Nonempty) (h0 : (0 : Lex (Fin d → ℤ)) ∉ Y)
    (hsub : X ⊆ X.biUnion (fun x => Y.image (fun y => x + y))) :
    X.card + Y.card ≤ (X.biUnion (fun x => Y.image (fun y => x + y))).card := by
  classical
  let S := X.biUnion (fun x => Y.image (fun y => x + y))
  let xmin := X.min' hX
  let xmax := X.max' hX
  have hxmin : xmin ∈ X := Finset.min'_mem X hX
  have hxmax : xmax ∈ X := Finset.max'_mem X hX
  let Yneg := Y.filter (fun y => y < 0)
  let Ypos := Y.filter (fun y => 0 < y)
  have hYsplit : Y = Yneg ∪ Ypos := by
    ext y
    simp only [Yneg, Ypos, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hy
      have hne : y ≠ 0 := fun h => h0 (h ▸ hy)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hy, hlt⟩
      · exact Or.inr ⟨hy, hgt⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hYdisj : Disjoint Yneg Ypos := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Yneg, Ypos, Finset.mem_filter] at h1 h2
    exact not_lt.mpr (le_of_lt h1.2) h2.2
  let A := Yneg.image (fun y => xmin + y)
  let C := Ypos.image (fun y => xmax + y)
  have hA_sub : A ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨xmin, hxmin, Finset.mem_image.mpr ⟨y, (Finset.mem_filter.mp hy).1, rfl⟩⟩
  have hC_sub : C ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨xmax, hxmax, Finset.mem_image.mpr ⟨y, (Finset.mem_filter.mp hy).1, rfl⟩⟩
  have hA_lt : ∀ z ∈ A, z < xmin := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hy0 : y < 0 := (Finset.mem_filter.mp hy).2
    simpa using add_lt_add_left hy0 xmin
  have hC_gt : ∀ z ∈ C, xmax < z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hy0 : 0 < y := (Finset.mem_filter.mp hy).2
    simpa using add_lt_add_left hy0 xmax
  have hAX : Disjoint A X := by
    rw [Finset.disjoint_left]
    intro z hzA hzX
    exact not_lt.mpr (Finset.min'_le X z hzX) (hA_lt z hzA)
  have hXC : Disjoint X C := by
    rw [Finset.disjoint_left]
    intro z hzX hzC
    exact not_lt.mpr (Finset.le_max' X z hzX) (hC_gt z hzC)
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro z hzA hzC
    have h1 := hA_lt z hzA
    have h2 := hC_gt z hzC
    have h3 : xmin ≤ xmax := Finset.min'_le X xmax hxmax
    exact not_lt.mpr (le_trans (le_of_lt h1) h3) h2
  have hcardA : A.card = Yneg.card :=
    Finset.card_image_of_injective _ (fun y1 y2 h => add_left_cancel h)
  have hcardC : C.card = Ypos.card :=
    Finset.card_image_of_injective _ (fun y1 y2 h => add_left_cancel h)
  have hsub3 : A ∪ X ∪ C ⊆ S :=
    Finset.union_subset (Finset.union_subset hA_sub hsub) hC_sub
  have hcard_le := Finset.card_le_card hsub3
  have hdisj_AX_C : Disjoint (A ∪ X) C := Finset.disjoint_union_left.mpr ⟨hAC, hXC⟩
  rw [Finset.card_union_of_disjoint hdisj_AX_C, Finset.card_union_of_disjoint hAX,
      hcardA, hcardC] at hcard_le
  have hYcard : Y.card = Yneg.card + Ypos.card := by
    rw [hYsplit, Finset.card_union_of_disjoint hYdisj]
  change X.card + Y.card ≤ S.card
  omega

private lemma sparse_paving_swap_isBase {G : Type} {N : Matroid G} (hNfin : N.Finite)
    (hpav : ∀ X ⊆ N.E, X.encard + 1 = N.eRank → N.Indep X)
    (hdpav : ∀ X ⊆ (N✶).E, X.encard + 1 = (N✶).eRank → (N✶).Indep X)
    {H : Set G} (hH_sub : H ⊆ N.E) (hH_card : H.encard = N.eRank) (hH_not : ¬ N.IsBase H)
    {x y : G} (hx : x ∈ H) (hy : y ∈ N.E) (hyH : y ∉ H) :
    N.IsBase (insert y (H \ {x})) := by
  let I : Set G := H \ {x}
  have hI_sub : I ⊆ N.E := Set.Subset.trans Set.sdiff_subset hH_sub
  have hI_card : I.encard + 1 = N.eRank := by
    rw [← hH_card, ← Set.encard_insert_of_notMem (by simp [I] : x ∉ I),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]
  have hI_indep : N.Indep I := hpav I hI_sub hI_card
  have hH_eq : insert x I = H := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]
  have hy_notI : y ∉ I := fun h => hyH h.1
  have hindep_base : ∀ J ⊆ N.E, J.encard = N.eRank → N.Indep J → N.IsBase J := by
    intro J hJsub hJcard hJind
    rcases hJind.exists_isBase_superset with ⟨B, hB, hJB⟩
    have hBfin : B.Finite := hNfin.ground_finite.subset hB.subset_ground
    have hJfin : J.Finite := hNfin.ground_finite.subset hJsub
    have hBeq : J = B :=
      Set.Finite.eq_of_subset_of_encard_le hJfin hJB (by rw [hB.encard_eq_eRank, hJcard])
    exact hBeq ▸ hB
  have hH_not_ind : ¬ N.Indep (insert x I) := by
    intro hind
    rw [hH_eq] at hind
    exact hH_not (hindep_base H hH_sub hH_card hind)
  have hx_cl : x ∈ N.closure I := by
    by_contra hnot
    have : N.Indep (insert x I) :=
      (hI_indep.insert_indep_iff).mpr (Or.inl ⟨hH_sub hx, hnot⟩)
    exact hH_not_ind this
  have hH'_sub : insert y I ⊆ N.E := Set.insert_subset hy hI_sub
  have hH'_card : (insert y I).encard = N.eRank := by
    rw [Set.encard_insert_of_notMem hy_notI, hI_card]
  by_contra hH'_not
  have hH'_not_ind : ¬ N.Indep (insert y I) := fun hind =>
    hH'_not (hindep_base (insert y I) hH'_sub hH'_card hind)
  have hy_cl : y ∈ N.closure I := by
    by_contra hnot
    have : N.Indep (insert y I) :=
      (hI_indep.insert_indep_iff).mpr (Or.inl ⟨hy, hnot⟩)
    exact hH'_not_ind this
  let U : Set G := insert y H
  have hU_sub : U ⊆ N.E := Set.insert_subset hy hH_sub
  have hU_card : U.encard = N.eRank + 1 := by
    rw [Set.encard_insert_of_notMem hyH, hH_card]
  let K : Set G := N.E \ U
  have hK_sub : K ⊆ (N✶).E := Set.sdiff_subset
  rcases hI_indep.exists_isBase_superset with ⟨B0, hB0, _⟩
  have hB0d : (N✶).IsBase (N.E \ B0) := hB0.compl_isBase_dual
  have hE_fin : N.E.Finite := hNfin.ground_finite
  have hN_rk_fin : N.eRank ≠ ⊤ := by
    rw [← hB0.encard_eq_eRank]
    exact (hE_fin.subset hB0.subset_ground).encard_lt_top.ne
  have hK_card : K.encard + 1 = (N✶).eRank := by
    have h1 : K.encard + U.encard = N.E.encard := Set.encard_sdiff_add_encard_of_subset hU_sub
    have h2 : (N.E \ B0).encard + B0.encard = N.E.encard :=
      Set.encard_sdiff_add_encard_of_subset hB0.subset_ground
    rw [hU_card, ← add_assoc, add_right_comm] at h1
    rw [hB0d.encard_eq_eRank, hB0.encard_eq_eRank] at h2
    have h3 : (K.encard + 1) + N.eRank = (N✶).eRank + N.eRank := by
      rw [h1, h2]
    exact WithTop.add_right_cancel hN_rk_fin h3
  have hK_ind : (N✶).Indep K := hdpav K hK_sub hK_card
  rcases hK_ind.exists_isBase_superset with ⟨D, hD, hKD⟩
  have hB : N.IsBase (N.E \ D) := by
    have h := hD.compl_isBase_dual
    simpa using h
  have hB_sub_U : N.E \ D ⊆ U := by
    intro z hz
    by_contra hzU
    exact hz.2 (hKD ⟨hz.1, hzU⟩)
  have hU_sub_cl : U ⊆ N.closure I := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hzH
    · exact hy_cl
    · by_cases hzx : z = x
      · exact hzx ▸ hx_cl
      · exact N.subset_closure I hI_sub ⟨hzH, hzx⟩
  have hB_sub_cl : N.E \ D ⊆ N.closure I := Set.Subset.trans hB_sub_U hU_sub_cl
  have hrk_le : N.eRk (N.E \ D) ≤ N.eRk (N.closure I) := N.eRk_mono hB_sub_cl
  rw [hB.eRk_eq_eRank, N.eRk_closure_eq, hI_indep.eRk_eq_encard, ← hI_card] at hrk_le
  have hIfin : I.Finite := hE_fin.subset hI_sub
  rw [← hIfin.cast_ncard_eq] at hrk_le
  have hnat_le : I.ncard + 1 ≤ I.ncard := by exact_mod_cast hrk_le
  omega

private lemma encard_range_fin {G : Type} {k : ℕ} {f : Fin k → G} (hf : Function.Injective f) :
    (Set.range f).encard = k := by
  rw [← Set.image_univ, hf.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro G _ _ M N hMfin hNfin hMloop hNloop hMrk_pos hMrk_eq hsp hcard_eq h0N k a ha_inj ha_base
  have hME_fin : M.E.Finite := hMfin.ground_finite
  have hNE_fin : N.E.Finite := hNfin.ground_finite
  let ME : Finset G := hME_fin.toFinset
  let NE : Finset G := hNE_fin.toFinset
  have hME_mem : ∀ x, x ∈ ME ↔ x ∈ M.E := fun x => hME_fin.mem_toFinset
  have hNE_mem : ∀ x, x ∈ NE ↔ x ∈ N.E := fun x => hNE_fin.mem_toFinset
  have hME_card : ME.card = M.E.ncard := by
    rw [← Set.ncard_coe_finset ME]
    congr 1; ext x; exact hME_mem x
  have hNE_card : NE.card = N.E.ncard := by
    rw [← Set.ncard_coe_finset NE]
    congr 1; ext x; exact hNE_mem x
  have hk_eq_rk : (k : ℕ∞) = N.eRank := by
    rw [← hMrk_eq, ← ha_base.encard_eq_eRank, encard_range_fin ha_inj]
  have hk_pos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    rw [← hMrk_eq] at hk_eq_rk
    rw [← hk_eq_rk] at hMrk_pos
    simp at hMrk_pos
  rcases exists_linear_order_embedding (ME ∪ NE) with ⟨d, f, hf_inj⟩
  let H := AddSubgroup.closure ((ME ∪ NE : Finset G) : Set G)
  have hME_H : ∀ x ∈ ME, x ∈ H := fun x hx =>
    AddSubgroup.subset_closure (by simp [hx])
  have hNE_H : ∀ x ∈ NE, x ∈ H := fun x hx =>
    AddSubgroup.subset_closure (by simp [hx])
  let emb : G → Lex (Fin d → ℤ) := fun x =>
    if hx : x ∈ H then f ⟨x, hx⟩ else 0
  have hemb_inj : ∀ x ∈ H, ∀ y ∈ H, emb x = emb y → x = y := by
    intro x hx y hy hxy
    simp only [emb, hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (hf_inj hxy)
  have hemb_add : ∀ x ∈ H, ∀ y ∈ H, emb (x + y) = emb x + emb y := by
    intro x hx y hy
    have hxy : x + y ∈ H := H.add_mem hx hy
    simp only [emb, hx, hy, hxy, ↓reduceDIte]
    exact f.map_add ⟨x, hx⟩ ⟨y, hy⟩
  have hemb_zero : emb 0 = 0 := by
    simp only [emb, H.zero_mem, ↓reduceDIte]
    exact f.map_zero
  let B : Fin k → Finset G := fun i => NE.filter (fun y => a i + y ∉ ME)
  have ha_mem_ME : ∀ i, a i ∈ ME := fun i =>
    (hME_mem _).mpr (ha_base.subset_ground ⟨i, rfl⟩)
  have hhall : ∀ s : Finset (Fin k), s.card ≤ (s.biUnion B).card := by
    intro s
    by_cases hs : s.Nonempty
    · let U := s.biUnion B
      let Y := NE \ U
      by_cases hY : Y.Nonempty
      · let X := s.image (fun i => emb (a i))
        let YL := Y.image emb
        let ML := ME.image emb
        have hX_card : X.card = s.card := by
          apply Finset.card_image_of_injOn
          intro i _ j _ hij
          exact ha_inj (hemb_inj _ (hME_H _ (ha_mem_ME i)) _ (hME_H _ (ha_mem_ME j)) hij)
        have hYL_card : YL.card = Y.card := by
          apply Finset.card_image_of_injOn
          intro y1 hy1 y2 hy2 hy12
          exact hemb_inj _ (hNE_H _ (Finset.mem_sdiff.mp hy1).1) _
            (hNE_H _ (Finset.mem_sdiff.mp hy2).1) hy12
        have hML_card : ML.card = ME.card := by
          apply Finset.card_image_of_injOn
          intro x1 hx1 x2 hx2 hx12
          exact hemb_inj _ (hME_H _ hx1) _ (hME_H _ hx2) hx12
        have hsum_sub : X.biUnion (fun x => YL.image (fun y => x + y)) ⊆ ML := by
          intro z hz
          rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hz2⟩
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨y, hy, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
          have hgNE : g ∈ NE := (Finset.mem_sdiff.mp hg).1
          have hgU : g ∉ U := (Finset.mem_sdiff.mp hg).2
          have hag : a i + g ∈ ME := by
            by_contra hnot
            exact hgU (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hgNE, hnot⟩⟩)
          rw [← hemb_add _ (hME_H _ (ha_mem_ME i)) _ (hNE_H _ hgNE)]
          exact Finset.mem_image.mpr ⟨a i + g, hag, rfl⟩
        have hsum_ge := sumset_card_ge_add_sub_one X YL (hs.image _) (hY.image _)
        have hle_ML := Finset.card_le_card hsum_sub
        have hU_sub_NE : U ⊆ NE := Finset.biUnion_subset.mpr (fun i _ => Finset.filter_subset _ _)
        have hY_card : Y.card + U.card = NE.card := by
          rw [Finset.card_sdiff_add_card_eq_card hU_sub_NE]
        change s.card ≤ U.card
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hY
        have hU_eq : U = NE := by
          have hU_sub_NE : U ⊆ NE := Finset.biUnion_subset.mpr (fun i _ => Finset.filter_subset _ _)
          ext x
          constructor
          · exact fun hx => hU_sub_NE hx
          · intro hx
            by_contra hnot
            have : x ∈ Y := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
            rw [hY] at this
            simp at this
        have hs_le : s.card ≤ k := by
          calc s.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ s
            _ = k := Fintype.card_fin k
        have hk_le_ME : k ≤ ME.card := by
          have h1 : (Finset.univ.image a).card = k := by
            rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
          have h2 : Finset.univ.image a ⊆ ME := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact ha_mem_ME i
          exact h1 ▸ Finset.card_le_card h2
        change s.card ≤ U.card
        rw [hU_eq]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs; simp
  have hall_gt : k < (Finset.univ.biUnion B).card := by
    let U := Finset.univ.biUnion B
    let Y := NE \ U
    change k < U.card
    have hU_sub_NE : U ⊆ NE := Finset.biUnion_subset.mpr (fun i _ => Finset.filter_subset _ _)
    have hY_card : Y.card + U.card = NE.card := Finset.card_sdiff_add_card_eq_card hU_sub_NE
    by_contra hle
    have hU_eq_k : U.card = k := by
      have hge := hhall Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hge
      change k ≤ U.card at hge
      omega
    have hk_le_ME : k ≤ ME.card := by
      have h1 : (Finset.univ.image a).card = k := by
        rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
      have h2 : Finset.univ.image a ⊆ ME := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact ha_mem_ME i
      exact h1 ▸ Finset.card_le_card h2
    have hY_pos : 0 < Y.card := by omega
    have hY : Y.Nonempty := Finset.card_pos.mp hY_pos
    let X := (Finset.univ : Finset (Fin k)).image (fun i => emb (a i))
    let YL := Y.image emb
    let ML := ME.image emb
    have hX_ne : X.Nonempty := by
      refine ⟨emb (a ⟨0, hk_pos⟩), Finset.mem_image.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, rfl⟩⟩
    have hX_card : X.card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
      intro i _ j _ hij
      exact ha_inj (hemb_inj _ (hME_H _ (ha_mem_ME i)) _ (hME_H _ (ha_mem_ME j)) hij)
    have hYL_card : YL.card = Y.card := by
      apply Finset.card_image_of_injOn
      intro y1 hy1 y2 hy2 hy12
      exact hemb_inj _ (hNE_H _ (Finset.mem_sdiff.mp hy1).1) _
        (hNE_H _ (Finset.mem_sdiff.mp hy2).1) hy12
    have hML_card : ML.card = ME.card := by
      apply Finset.card_image_of_injOn
      intro x1 hx1 x2 hx2 hx12
      exact hemb_inj _ (hME_H _ hx1) _ (hME_H _ hx2) hx12
    have hsum_sub : X.biUnion (fun x => YL.image (fun y => x + y)) ⊆ ML := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hz2⟩
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
      have hgNE : g ∈ NE := (Finset.mem_sdiff.mp hg).1
      have hgU : g ∉ U := (Finset.mem_sdiff.mp hg).2
      have hag : a i + g ∈ ME := by
        by_contra hnot
        exact hgU (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hgNE, hnot⟩⟩)
      rw [← hemb_add _ (hME_H _ (ha_mem_ME i)) _ (hNE_H _ hgNE)]
      exact Finset.mem_image.mpr ⟨a i + g, hag, rfl⟩
    have hsum_ge1 := sumset_card_ge_add_sub_one X YL hX_ne (hY.image _)
    have hsum_eq_ML : X.biUnion (fun x => YL.image (fun y => x + y)) = ML :=
      Finset.eq_of_subset_of_card_le hsum_sub (by omega)
    have hX_sub_ML : X ⊆ ML := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact Finset.mem_image.mpr ⟨a i, ha_mem_ME i, rfl⟩
    have h0_not_YL : (0 : Lex (Fin d → ℤ)) ∉ YL := by
      intro h0mem
      rcases Finset.mem_image.mp h0mem with ⟨g, hg, hg0⟩
      have hgNE : g ∈ NE := (Finset.mem_sdiff.mp hg).1
      have hg_eq0 : g = 0 := hemb_inj g (hNE_H g hgNE) 0 H.zero_mem (hg0.trans hemb_zero.symm)
      exact h0N (hg_eq0 ▸ (hNE_mem g).mp hgNE)
    have hsum_ge2 := sumset_card_ge_add_of_subset X YL hX_ne h0_not_YL (hsum_eq_ML.symm ▸ hX_sub_ML)
    rw [hsum_eq_ML] at hsum_ge2
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective B).mp hhall with ⟨b, hb_inj, hb_mem⟩
  have hb_NE : ∀ i, b i ∈ N.E := fun i => (hNE_mem _).mp (Finset.mem_filter.mp (hb_mem i)).1
  have hb_notM : ∀ i, a i + b i ∉ M.E := fun i h =>
    (Finset.mem_filter.mp (hb_mem i)).2 ((hME_mem _).mpr h)
  by_cases hbase : N.IsBase (Set.range b)
  · exact ⟨b, hb_inj, hbase, hb_notM⟩
  · have hrange_card : (Finset.univ.image b).card = k := by
      rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
    have hex_y : ∃ y ∈ Finset.univ.biUnion B, y ∉ Finset.univ.image b := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.biUnion B ⊆ Finset.univ.image b := hall
      have := Finset.card_le_card hsub
      omega
    rcases hex_y with ⟨y, hyU, hyb⟩
    rcases Finset.mem_biUnion.mp hyU with ⟨i0, _, hyBi0⟩
    have hyNE : y ∈ N.E := (hNE_mem _).mp (Finset.mem_filter.mp hyBi0).1
    have hy_notM : a i0 + y ∉ M.E := fun h =>
      (Finset.mem_filter.mp hyBi0).2 ((hME_mem _).mpr h)
    have hy_not_range : y ∉ Set.range b := by
      rintro ⟨j, rfl⟩
      exact hyb (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    let b' : Fin k → G := Function.update b i0 y
    have hb'_inj : Function.Injective b' := by
      intro i j hij
      by_cases hi : i = i0 <;> by_cases hj : j = i0
      · exact hi.trans hj.symm
      · subst hi
        simp only [b', Function.update_self, Function.update_of_ne hj] at hij
        exact absurd ⟨j, hij.symm⟩ hy_not_range
      · subst hj
        simp only [b', Function.update_self, Function.update_of_ne hi] at hij
        exact absurd ⟨i, hij⟩ hy_not_range
      · simp only [b', Function.update_of_ne hi, Function.update_of_ne hj] at hij
        exact hb_inj hij
    have hb'_range : Set.range b' = insert y (Set.range b \ {b i0}) := by
      ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i = i0
        · subst hi; simp [b']
        · right
          simp only [b', Function.update_of_ne hi]
          exact ⟨⟨i, rfl⟩, fun h => hi (hb_inj h)⟩
      · rintro (rfl | ⟨⟨i, rfl⟩, hne⟩)
        · exact ⟨i0, by simp [b']⟩
        · have hi : i ≠ i0 := fun h => hne (h ▸ rfl)
          exact ⟨i, by simp [b', Function.update_of_ne hi]⟩
    have hb'_base : N.IsBase (Set.range b') := by
      rw [hb'_range]
      have hH_sub : Set.range b ⊆ N.E := by rintro _ ⟨i, rfl⟩; exact hb_NE i
      have hH_card : (Set.range b).encard = N.eRank := by
        rw [encard_range_fin hb_inj, hk_eq_rk]
      exact sparse_paving_swap_isBase hNfin hsp.1 hsp.2 hH_sub hH_card hbase
        ⟨i0, rfl⟩ hyNE hy_not_range
    have hb'_notM : ∀ i, a i + b' i ∉ M.E := by
      intro i
      by_cases hi : i = i0
      · subst hi; simpa [b'] using hy_notM
      · simpa [b', Function.update_of_ne hi] using hb_notM i
    exact ⟨b', hb'_inj, hb'_base, hb'_notM⟩
