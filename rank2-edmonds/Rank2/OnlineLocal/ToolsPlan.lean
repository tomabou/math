import Rank2.OnlineLocal.Collect
import Rank2.Online.Stages
import Rank2.Reach.Speed

/-! A single plan of bordered solvers for every input shape. The
warm and alignment components need only be supplied for their fixed
shapes. The online implementation of a call is independent of the
proof of the size hypotheses. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Border
open Online Reach Polynomial

abbrev ToolsPlan := ∀ d m, Tools d m

def Rated (f : ToolsPlan) : Prop :=
  ∃ (l C G : ℕ) (P Q : ℕ[X]), ∀ d m : ℕ, l*Rank2.width m^2 ≤ d →
    Reach.Fits (f d m) (C*dim m^3) G P Q

structure Executes (f : ToolsPlan) (c a : ℕ) where
  resolve : ∀ d m, EC (Reach.resolve (f d m).search (f d m).piv (f d m).align) c a
  solve : ∀ d m, EC (f d m).solve c 0
  ample : a+1024 ≤ c

variable {f : ToolsPlan} {c a : ℕ}

@[macro_inline] def Executes.test (e : Executes f c a) (d m : ℕ) (J : Type)
    [Fintype J] [Address J] [Listing J] (z : ℕ) (hz : z=Fintype.card J)
    (he : Listing.fee J ≤ 1) :
    EC (tested (f d m) J) (c+512) 32 :=
  runTest (e:=f d m) (e.resolve d m) (e.solve d m) J z hz he e.ample

theorem Rated.tests (h : Rated f) :
    ∃ (l C : ℕ) (S : ℕ[X]), ∀ d m, l*Rank2.width m^2 ≤ d →
      ∀ (J : Type) [Fintype J] [Address J], Fintype.card J ≤ m*2 →
        Finds (tested (f d m) J) (C*Rank2.width m^6) S := by
  obtain ⟨l,C,G,P,Q,hs⟩ := h
  obtain ⟨S,hS⟩ := height_bound P Q G
  refine ⟨l,1000000*C,S,?_⟩
  intro d m hd J _ _ hj
  have he := hj.trans (show m*2 ≤ dim m by unfold dim Rank2.width;omega)
  rw [tested_eq _ hj]
  exact raise_finds (finds (hs d m hd) he (hS d m)) (bound _ _)

end Rank2.OnlineLocal.Border
