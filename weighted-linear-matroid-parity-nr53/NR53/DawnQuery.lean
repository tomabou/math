import NR53.DawnPair
import NR53.DawnLive
import NR53.DawnSide

/-! A projection of one passive list uses only the given two-sided directory and membership tests. -/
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

def projectBin (a : Filing) (g : Log.Book) (b : Reserve.Strand.Bin) :=
  let i := a.1 (b.1.1.2 0)
  portion b i (Log.member g i) (Log.member g (alternative a i))

theorem fixed_alternative {f : X → Filing} {k : X → ℕ} (z : Fixed F f) (u : Fixed F k) :
    Fixed F (fun x => alternative (f x) (k x)) := by
  have a := (z.snd.fst.get u).fst.snd
  exact Fixed.by_test ((a.get (.num 0)).eq u) (a.get (.num 1)) (a.get (.num 0))

theorem fixed_projectBin {f : X → Filing} {g : X → Log.Book} {b : X → Reserve.Strand.Bin}
    (z : Fixed F f) (q : Fixed F g) (l : Fixed F b) :
    Fixed F (fun x => projectBin (f x) (g x) (b x)) := by
  have i := z.fst.get (l.fst.fst.snd.get (.num 0))
  exact fixed_portion l i (Log.fixed_member q i) (Log.fixed_member q (fixed_alternative z i))

def byKey (a : Filing) (g : Log.Book) (q : Filing) (v : Bool) (k : ℕ) :=
  projectBin a g (binAt q.2 (sideSlot k v))

theorem fixed_byKey {a b : X → Filing} {g : X → Log.Book} {j : X → ℕ}
    (z : Fixed F a) (q : Fixed F g) (l : Fixed F b) (v : Bool) (r : Fixed F j) :
    Fixed F (fun x => byKey (a x) (g x) (b x) v (j x)) := by
  have k := fixed_sideSlot r (.bit v)
  exact fixed_projectBin z q ((l.snd.fst.get k).pair (l.snd.snd.get k))

end NR53.Front.Look.ScanEnv
