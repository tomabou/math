import Rank2.Online.Transform

/-! Empty-domain guards. A shortcut may be taken only with a proof
that the skipped source instructions leave the state and peak unchanged. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B : Wire} {I J α : Type} {c a : ℕ}

theorem Listing.empty_iff (I : Type) [Fintype I] [Address I] [Listing I] :
    empty I = true ↔ Fintype.card I = 0 := by
  rw [test,← List.length_eq_zero_iff,length]

@[macro_inline] def EF'.skip {p : Flow A A α} {v : J → α} (j : J)
    (h : ∀ {K : Type} [Field K] [DecidableEq K] (g : K → ℕ) (x : A K),
      Trace p g x x (v j) 0 0) : EF' p v c 1 where
  run _ x := .step (j,x) 16
  ok := fun g _ _ hx => ⟨_,0,h g _,hx,Credit.sm _ _ (show 16 ≤ 16384 by decide)⟩
  same := fun _ _ _ => ⟨rfl,rfl⟩

@[macro_inline] def EF'.guard {p : Flow A B α} {v : J → α}
    (I : Type) [Fintype I] [Address I] [Listing I]
    (h : IsEmpty I → EF' p v c a) (e : 0 < Fintype.card I → EF' p v c a) :
    EF' p v c (a+1) where
  run g x :=
    let f := if hi : Listing.empty I then h (Fintype.card_eq_zero_iff.mp
      ((Listing.empty_iff I).mp hi)) else e (Nat.pos_of_ne_zero
        (fun hh => hi ((Listing.empty_iff I).mpr hh)))
    tick (f.run g x)
  ok := by
    intro K _ _ N g x y hx
    dsimp only
    generalize (if hi : Listing.empty I = true then _ else _ : EF' p v c a) = f
    obtain ⟨s,u,ht,hr,hc⟩ := f.ok g hx
    exact ⟨s,u,ht,hr,hc.charge (by decide)⟩
  same := by
    intro K _ _ g f x
    dsimp only
    generalize (if hi : Listing.empty I = true then _ else _ : EF' p v c a) = t
    exact (t.same g f x).tick

end Rank2.Online
