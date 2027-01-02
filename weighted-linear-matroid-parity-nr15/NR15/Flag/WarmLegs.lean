import NR15.Flag.CapeNode
import NR15.Flag.QuayMount
import NR15.Flag.QuayMask
import NR15.Flag.ZoneStamp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ}
    {d e : Market.Desk F} {K K' : Grid F}

/-- Matching identities for true input legs, supplied independently of
the current numbering of axes and the number of private leaves. -/
structure Legs (x : Cabinet F) (w : Log) (σ : Fin n → Fin m)
    (a a' : Fold.Panel F) (u u' : Epoch.Codes) : Prop where
  room : u'.1 = u.1
  raw : ∀ i, survives x w i → Epoch.raw u' (σ i).val = Epoch.raw u i.val
  serial : ∀ i, survives x w i →
    Fold.Panel.serial a' (σ i).val = Fold.Panel.serial a i.val
  peer : ∀ i j, survives x w i → survives x w j → Fold.Panel.peer a i.val = j.val →
    Fold.Panel.peer a' (σ i).val = (σ j).val

namespace Epoch.Change
variable {a : Change d e} {i : Fin d.n} (v : a.Valid)

theorem ordinary_leg (p : Level.Sound d.n (world d)) (h : a.saved i) :
    ∃ j, i = sideOn d j := by
  obtain ⟨z,t,_,g⟩ := h
  have w := Ridge.vicinity p (i:=i) (Set.mem_toFinset.mp g) (mem_nodes.mp t).2
  have m := (Ridge.members p ((Nat.zero_le _).trans_lt w)).2
  have c := Ordered.Slice.start (x:=world d) d.c.stack
  have u : i ∈ Level.cell (world d) 0 (d.R.hub (d.R.ofAxis i)) :=
    c.site rfl (Nat.zero_le _)
  have y : Level.head (world d) i 0 = d.R.hub (d.R.ofAxis i) :=
    congrArg Prod.fst (Ridge.spot_eq p u)
  rw [y,← c.cell (i:=i) rfl (Nat.zero_le _)] at m
  exact ((d.q.real_part d.c i).mpr (large_private d _ ⟨m⟩)).imp
    (fun _ eq => eq.symm)

include v
theorem Valid.legs (size : Size) (S : Window.Stored (dep d) K)
    (T : Window.Stored (dep e) K') :
    Legs (world d) a.log a.σ (mounted d K) (mounted e K') (codes size d) (codes size e) := by
  have r := profiled d S
  have r' := profiled e T
  refine ⟨rfl,fun i h => v.raw_eq size h (ordinary_leg r.sound (a:=a) h),?_,?_⟩
  · intro i h
    obtain ⟨⟨j,b⟩,rfl⟩ := ordinary_leg r.sound (a:=a) h
    obtain ⟨l,h₀,h₁⟩ := v.serial _ _ h
    change a.σ (sideOn d (j,b)) = sideOn e (l,b) at h₁
    rw [h₁,r'.serial _ l (by simp [sideOn,Branched.layout,Reprice.Task.name]),
      r.serial _ j (by simp [sideOn,Branched.layout,Reprice.Task.name])]
    exact h₀
  intro i j h k b
  obtain ⟨⟨l,t⟩,rfl⟩ := ordinary_leg r.sound (a:=a) h
  have eq : sideOn d (l,!t) = j := Fin.ext ((ordinary d (l,t)).symm.trans b)
  subst j
  obtain ⟨j,g,y⟩ := v.serial _ _ h
  obtain ⟨j',g',y'⟩ := v.serial _ _ k
  change a.σ (sideOn d (l,t)) = sideOn e (j,t) at y
  change a.σ (sideOn d (l,!t)) = sideOn e (j',!t) at y'
  rw [y,y',show j' = j from Fin.ext (g'.trans g.symm)]
  exact ordinary e _

end Epoch.Change
end NR15.Flag.Aux
