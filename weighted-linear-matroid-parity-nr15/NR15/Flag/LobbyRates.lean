import NR15.Flag.LobbyLedger


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}


theorem mate_rev (t : mates a i j) : mates a j i := by
  obtain ⟨g,b,rfl,rfl⟩ := t
  exact ⟨g,!b,rfl,by simp⟩

theorem mate_ne (t : mates a i j) : i ≠ j := by
  obtain ⟨g,b,rfl,rfl⟩ := t
  intro h
  simpa using congrArg Prod.snd (a.pair h)

theorem mate_one {i' : Fin n} (t : mates a i j) (v : mates a i i') : j = i' := by
  obtain ⟨g,b,rfl,rfl⟩ := t
  obtain ⟨k,d,h,rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (a.pair h)
  rfl

theorem companion (v : α.Pairs (mates a)) (t : i ∈ α.zone) :
    ∃ j ∈ α.zone, mates a i j := by
  induction α with
  | void => exact t.elim
  | pair =>
    rcases t with rfl|rfl
    · exact ⟨_,.inr rfl,v⟩
    exact ⟨_,.inl rfl,mate_rev v⟩
  | merge _ _ k l =>
    rcases t with t|t
    · obtain ⟨j,b,w⟩ := k v.1 t
      exact ⟨j,.inl b,w⟩
    obtain ⟨j,b,w⟩ := l v.2 t
    exact ⟨j,.inr b,w⟩
  | stretchBy _ _ k => exact k v t

theorem PayIn.bill (t : PayIn c f π q) (v : i ∈ c.zone)
    (z : mates a j i) (u : part f j = {j,i}) : q j + q i = π j + π i := by
  have y : f i = j := (Set.ext_iff.mp u i).mpr (Or.inr rfl)
  simpa only [y] using t i v (by rw [y];exact mate_ne (mate_rev z))

namespace Match
open Wedge.Recover Ledger
variable (m : Matches (menu a c π q σ) f d)
include m

theorem due (sp : Space a c)
    (old : History (mates a) k c ρ π σ E η δ) (t : PayIn c f π q) (w : i ∈ d.zone) :
    ∃ j, mates a i j ∧
      blend (.refl _) c η q i + blend (.refl _) c η q j = η i + η j := by
  induction m with
  | empty => exact w.elim
  | @pair i j y g u =>
    obtain ⟨v,_,_,b,e⟩ := y
    have r : i ∈ c.zone := by
      rw [sp.cover]
      obtain ⟨l,d,_,h⟩ := v
      exact ⟨_,h.symm⟩
    have a := t.bill r v u
    have l : blend (.refl _) c η q j + blend (.refl _) c η q i = η j + η i := by
      rw [blend_ordinary b,blend_ordinary e,old.ordinary_prices j b,old.ordinary_prices i e,a]
    rcases w with rfl|rfl
    · exact ⟨_,v,l⟩
    exact ⟨_,mate_rev v,by rw [add_comm,l,add_comm]⟩
  | @cut _ α _ y _ _ =>
    obtain ⟨l,b,_⟩ := y
    obtain ⟨j,e,h⟩ := companion (i:=i) (site_pairs sp.pairs b) w
    exact ⟨j,h,by rw [blend_hidden (b.below w),blend_hidden (b.below e)]; rfl⟩
  | merge _ _ x y => exact w.elim x y
  | rise _ y => exact y w

theorem rates (sp : Space a c) (z : d.zone = c.zone)
    (old : History (mates a) k c ρ π σ E η δ) (t : PayIn c f π q)
    (v : Brief.PairRates a J w η) : Brief.PairRates a J w (blend (.refl _) c η q) := by
  intro g
  have b : a.leg (g,false) ∈ d.zone := by rw [z,sp.cover]; exact ⟨_,rfl⟩
  obtain ⟨_,u,y⟩ := due m sp old t b
  have e : mates a (a.leg (g,false)) (a.leg (g,true)) := ⟨g,false,rfl,rfl⟩
  rw [mate_one u e] at y
  exact y.trans (v g)

end Match

end NR15.Flag.Lobby
