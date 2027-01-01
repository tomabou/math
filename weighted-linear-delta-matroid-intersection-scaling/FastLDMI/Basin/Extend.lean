import FastLDMI.Basin.Open

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}


namespace Fit
include w

theorem ordinary (x : Cull.Allowed (live d δ m a N) ρ) :
    ∃ y, blank ((A.zone \ (H ∪ t)) ∩ δ) y ∧ ∀ i, y ⬝ᵥ v i = ρ (seat i) := by
  obtain ⟨r,y,z⟩ := w.links.extend w.march (marked_zero.mpr (allowed.mp x).2)
  refine ⟨r,?_,fun _ => z _ (Nat.zero_le _)⟩
  intro i n
  obtain ⟨d,k⟩ := mem_inter.mp n
  exact y _ (mem_inter.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,k,mem_univ _⟩⟩)

theorem stars (x : Reef.Allow (visible o) ξ) (c : K) :
    ∃ y, blank ((H ∪ t) ∩ δ) y ∧ y p = c ∧
      ∀ e, Stop.ok l e → Atoll.fresh F y e = ξ e := by
  obtain ⟨r,j,k⟩ := Shield.realizes (Shield.audit_of_hidden w.hidden) w.hidden.vanish
    (fun i => ξ (.inl i)) (fun i b => x _ (by simp [visible,b]))
  let y := fun i => if i ∈ H then (if i = p then c else ξ (.inr i)) else r i
  have z (i) (m : i ∈ t) : y i = r i :=
    if_neg (disjoint_left.mp w.plan.tail.sep.symm m)
  refine ⟨y,?_,by simp [y,w.fielding.pivot],?_⟩
  · intro i e
    obtain ⟨v,u⟩ := mem_inter.mp e
    rcases mem_union.mp v with a|a
    · exact (w.pins.free i (w.plan.key _ a) u a).elim
    rw [z i a]
    exact j i (by rw [w.erase];exact mem_inter.mpr ⟨a,u⟩)
  rintro (i|i) t
  · exact (same_dot (w.book.inside i) z).trans (k i)
  obtain ⟨h,n⟩ := (w.fielding.mem i).mp t
  change y ⬝ᵥ Star.unitVec K i = _
  simp [y,h,n]

theorem image (d : Axis V) :
    Atoll.Image δ l (place p v) F (live d δ m a N) (visible o) := by
  refine ⟨w.clean,?_⟩
  intro ρ x ξ t₁
  obtain ⟨g,k,y⟩ := w.ordinary x
  obtain ⟨f,h',j,z⟩ := w.stars t₁ (ρ (hub a))
  let r i := if i ∈ H ∪ t then f i else if i ∈ A.zone then g i else 0
  have a' : ∀ i ∈ H ∪ t, r i = f i := fun _ m => if_pos m
  have b' : ∀ i ∈ A.zone \ (H ∪ t), r i = g i := by
    intro i m
    obtain ⟨e,b⟩ := mem_sdiff.mp m
    simp only [r,if_neg b,if_pos e]
  refine ⟨r,?_,?_,?_⟩
  · intro i y
    by_cases m : i ∈ H ∪ t
    · exact (a' _ m).trans (h' i (mem_inter.mpr ⟨m,y⟩))
    by_cases e : i ∈ A.zone
    · have b := mem_sdiff.mpr ⟨e,m⟩
      exact (b' _ b).trans (k i (mem_inter.mpr ⟨b,y⟩))
    simp only [r,if_neg m,if_neg e]
  · funext i
    rcases split i with ⟨i,rfl⟩|rfl|rfl
    · rw [TF.row,place,at_seat]
      exact (same_dot (w.links.supported w.march (Nat.zero_le _)) b').trans (y _)
    · rw [TF.row,place,at_hub,Star.dot_unit,a' _ (mem_union_left _ w.fielding.pivot),j]
    rw [TF.row,place,at_gap,dotProduct_zero,(allowed.mp x).1]
  intro e u
  refine (same_dot ?_ a').trans (z e u)
  cases e with
  | inl i => exact (w.book.inside i).mono subset_union_right
  | inr i => exact unit_supp _ (mem_union_left _ ((w.fielding.mem _).mp u).1)

end Fit


end
end FastLDMI.Basin
