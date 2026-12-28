import GMP.Vault.Install

/-! # Exact result and clock at the initial date -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


variable {F : Thick.Device W Data} {ask : Shelf.Get W} {u : Records.Desk (Machine F)}
variable {roll : Press.Roll W} {box : Thick.Kit W F.D} {data : Data}
  {files : ShelfOf F.Y} {next : F.Y} {ids : Array ℕ} {T : Records.Tables}
  {arg : Dispatch.Advance} {cap : ℕ}
variable {prep : Shelf.ReadWords W} {labels : ℕ × Posts.ArrayOf Tracks.Badge}

theorem install_eq
    (eq : (F.prepare.run (today box roll 0 data)).1 = (today box roll 0 data,next))
    (n m k cap : ℕ) (ids : Array ℕ) (T : Records.Tables) (s₀ : Shelf.Prepared W)
    (labels : ℕ × Posts.ArrayOf Tracks.Badge) :
    install F (box,s₀,labels,Thresholds.status n m k (cap+1) 0 (roll,T) ids data) =
      ((s₀,labels,Thresholds.status n m k (cap+1) 0 ((roll,box,(single next).1),T) ids data),
        (F.prepare.run (today box roll 0 data)).2+5) := by
  simp only [install,Thresholds.status,Tracks.atDate,frame,Cost.bind,refresh_eq eq]
  rfl

theorem declare_eq (total : Thick.Total F F.cost)
    {x : Shelf.Office W} {src : Plugs.Source W} {U : Plugs.Store}
    (st : (Press.stock prep x).1 = (x,src,U)) (round : (Delta.chart x).round = k)
    (setup : (F.init.run (src,k)).1 = box)
    (first : ((Press.declare prep).run x).1 =
      (x.1,labels,Thresholds.status n m k (cap+1) 0 (roll,T) ids data))
    (eq : (F.prepare.run (today box roll 0 data)).1 = (today box roll 0 data,next)) :
    (declare prep total).run x =
      ((x.1,labels,Thresholds.status n m k (cap+1) 0 ((roll,box,(single next).1),T) ids data),
        (Press.stock prep x).2 + (F.init.run (src,k)).2 + ((Press.declare prep).run x).2 +
          (F.prepare.run (today box roll 0 data)).2+8) := by
  simp only [declare,begin,Cost.bind,frame,st,round,setup,first,install_eq eq]
  congr 1
  omega

end GMP.Vault
