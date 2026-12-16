import Target

private theorem cone (S : Finset (ℕ × ℕ)) (h : fourAnimal S) :
    ∀ p ∈ S, p.1 ≤ 3 * p.2 := by
  intro p hp
  induction p using WellFounded.induction (measure (fun t : ℕ × ℕ => t.2)).wf with
  | h p ih =>
    rcases h.2 p hp with rfl | ⟨q, hq, k, hk, rfl⟩
    · decide
    · have hq' := ih q (show q.2 < q.2 + 1 by omega) hq
      dsimp
      omega

private def flipSite (p : ℕ × ℕ) : ℕ × ℕ := (3 * p.2 - p.1, p.2)

private theorem flip_twice {S : Finset (ℕ × ℕ)} (h : fourAnimal S) :
    (S.image flipSite).image flipSite = S := by
  rw [Finset.image_image]
  apply Eq.trans _ (show S.image id = S from Finset.image_id)
  exact Finset.image_congr (fun p hp => by
    have := cone S h p hp
    change flipSite (flipSite p) = p
    apply Prod.ext <;> simp only [flipSite]
    omega)

private theorem flip_animal {S : Finset (ℕ × ℕ)} (h : fourAnimal S) :
    fourAnimal (S.image flipSite) := by
  refine ⟨Finset.mem_image.mpr ⟨(0,0), h.1, rfl⟩, ?_⟩
  intro p hp
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  rcases h.2 a ha with rfl | ⟨q, hq, k, hk, rfl⟩
  · exact Or.inl rfl
  · have := cone S h q hq
    refine Or.inr ⟨flipSite q, Finset.mem_image_of_mem _ hq, 3-k, by omega, ?_⟩
    apply Prod.ext <;> simp only [flipSite]
    omega

private def rightHalf (p : ℕ × ℕ) : Prop := 3 * p.2 ≤ 2 * p.1

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨cone, ?_⟩
  intro n
  change fourCount leftHalf n = fourCount rightHalf n
  unfold fourCount
  refine Finset.card_bij' (fun S _ => S.image flipSite) (fun S _ => S.image flipSite)
    ?_ ?_ ?_ ?_
  all_goals
    intro S hS
    obtain ⟨hb, hc, ha, hs⟩ := Finset.mem_filter.mp hS
  all_goals try exact flip_twice ha
  all_goals
    refine Finset.mem_filter.mpr ⟨?_, ?_, flip_animal ha, ?_⟩
    · apply Finset.mem_powerset.mpr
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hy := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_powerset.mp hb hq)).2
      simp only [Finset.mem_product, Finset.mem_range, flipSite]
      constructor <;> omega
    · have hl := Finset.card_image_le (s := S.image flipSite) (f := flipSite)
      rw [flip_twice ha] at hl
      exact (le_antisymm Finset.card_image_le hl).trans hc
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have := hs q hq
      simp only [leftHalf, rightHalf, flipSite] at this ⊢
      omega
