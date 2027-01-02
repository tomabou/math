import NR53.DawnRule
import NR53.DawnQuery

/-! The sampled group of a nonempty list gives the right parent for every member. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}

theorem sample_pin (a : Filed w.guide.stage.pin a₃) (z : Finer w f)
    (b : BySide x.1.1.1.1.1.2 f a₄) (s : Bool) (k : ℕ)
    (u : hit (a₄.2.1 (sideSlot k s)) i.val) :
    a₃.1 ((a₄.2.1 (sideSlot k s)).1.2 0) = (w.guide.stage.pin i).val := by
  obtain ⟨p,h,e₀⟩ := u
  have t : hit (a₄.2.1 (sideSlot k s)) ((a₄.2.1 (sideSlot k s)).1.2 0) :=
    ⟨0,Nat.zero_lt_of_lt h,rfl⟩
  obtain ⟨j,e,r,_⟩ := (b.sheet (w:=w) s k _).mp t
  have u : hit (a₄.2.1 (sideSlot k s)) i.val := ⟨p,h,e₀⟩
  obtain ⟨l,x',v,_⟩ := (b.sheet (w:=w) s k _).mp u
  rw [Fin.ext x'] at v
  rw [← e,a.key,z j i (Fin.ext (r.trans v.symm))]

def OnSide (w : Look R x P) (f : Fin n → Fin n) (s : Bool) (k : ℕ) (d : Reserve.Shelf) :=
  Reserve.Exact d ∧ ∀ j, hit d j ↔ ∃ i : Fin n, i.val = j ∧
    (f i).val = k ∧ w.guide.velocity i = 1 ∧ w.dye i = s

/-! Each projected list contains precisely the passive members of the required side and key. -/
theorem byKey_exact (a : Filed w.guide.stage.pin a₃) (z : Finer w f) (g₀ : ActiveRead w g)
    (b : BySide x.1.1.1.1.1.2 f a₄) (s : Bool) (k : ℕ) :
    OnSide w f s k (byKey a₃ g a₄ s k) := by
  let j := sideSlot k s
  let p := a₃.1 ((a₄.2.1 j).1.2 0)
  have h := portion_ok (b.sync.ready j) p (Log.member g p) (Log.member g (alternative a₃ p))
  refine ⟨h.1,fun l => ?_⟩
  refine (h.2 l).trans ?_
  constructor
  · rintro ⟨m,v⟩
    obtain ⟨i,rfl,y,d⟩ := (b.sheet (w:=w) s k _).mp m
    have r : p = (w.guide.stage.pin i).val := sample_pin a z b s k m
    exact ⟨i,rfl,y,(passive_bit a g₀ i).mp (by rwa [r] at v),d⟩
  rintro ⟨i,rfl,y,e,d⟩
  have m := (b.sheet (w:=w) s k _).mpr ⟨i,rfl,y,d⟩
  have r : p = (w.guide.stage.pin i).val := sample_pin a z b s k m
  exact ⟨m,by rw [r];exact (passive_bit a g₀ i).mpr e⟩

end NR53.Front.Look.ScanEnv
