import FastLDMI.Tier.Visible.Touch

/-! # The number of neighbors is bounded by the pivot size plus depth -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Visible
open Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


def covered (F : Jobs V K k) (H : ℕ) :=
  ∀ v : V, (univ.filter (fun α : Fin k => v ∈ (F α).item.scope)).card ≤ H

theorem covered_of_walk (w : Walk t y p q es x a b) (g : Stream.Reach V t H) :
    covered es.get H := by
  intro v
  have h := Path.height w g v
  simpa [Stream.visits,← Stream.sum_get,Finset.sum_boole] using h

omit [Fintype V] [Field K] in
theorem neighbor_card (g : covered F H) (D : Finset (Fin m)) (s : Traverse.Entry V K) :
    (univ.filter (fun i => (neighbor F D s i).val)).card ≤
      D.card + (mandatory F k).card + H := by
  let S := univ.filter fun α : Fin k => s.origin ∈ (F α).item.scope
  have a : univ.filter (fun i => (neighbor F D s i).val) ⊆
      Schur.mask (Trial.top F D) ∪ S.image (probe m) := by
    intro j h
    obtain u|⟨i,f,rfl⟩ := (neighbor_val F D s j).mp (mem_filter.mp h).2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,u⟩)
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,f⟩))
  exact (card_le_card a).trans ((card_union_le ..).trans (Nat.add_le_add
    (Trial.principal_card F D).le (card_image_le.trans (g s.origin))))

omit [DecidableEq V] [Fintype V] [Field K] in
theorem port_injective (k : ℕ) (e : V ≃ Fin m) : Function.Injective (port k e) := by
  intro i j h
  exact e.injective (Fin.ext (congrArg (@Fin.val (GridSize m k)) h))

theorem neighbor_needed [DecidableEq K] (g : Regular t F) (u : idle t e D F α)
    (i j : Fin (GridSize m k)) (v : sight t e D F α.val i j)
    (w : Stream.spread (k+k) e (F α) i ≠ 0) :
    sight t e D F α.val (port k e (F α).origin) j ∧ (neighbor F D (F α) j).val := by
  obtain ⟨z,s,rfl⟩ := (Small.mem _ e _ _).mp (Small.spread_mem e (g.good α) w)
  rw [neighbor_val]
  have b := (g.good α).origin
  rcases v with a|a|a|a
  · exact (u.2 ⟨z,s,(top_port e z).mp a⟩).elim
  · exact ⟨.inr (.inl a),.inl a⟩
  · obtain ⟨β,rfl,y,v,d,q⟩ := a
    have p : z = v := port_injective k e q
    subst v
    have h := g.upper u s b d y
    exact ⟨.inr (.inr (.inl ⟨β,rfl,y,_,h,rfl⟩)),.inr ⟨β,h,rfl⟩⟩
  obtain ⟨β,a,_⟩ := a
  exact (port_ne_probe e z β a).elim

end
end FastLDMI.Tier.Visible
