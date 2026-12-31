import Rank2.UniformForest.Movement
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

namespace Movement

variable {o : Report s.Y} {e₀ : Departure s}

@[macro_inline] def done
    (u : Fin m → Fin 2) (hu : u=e₀.anchors)
    (mail : Exterior.Mail m p) (hm : Exterior.Holds e₀.flight.ledger mail)
    (hl : e₀.legal)
    (L : Road m) (hL : L.Fits e₀.flight.scope)
    (d₀ : Support m) (hd : d₀ = e₀.flight.scope)
    (ch : Flags s.Y e₀.flight.changes) (z : ℕ) (hz : z = e₀.flight.scale) :
    FF' (Flow.send (V:=fun _ : Departure s => Point m) e₀ (.arg : Code (Point m) _))
      view c 2 := by
  let g := Guard.wrap e₀
  have he : g.spec = e₀ := Guard.spec_wrap e₀
  let v : Movement s :=
    ⟨g,u,by rw [he,hu],mail,by rw [he];exact hm,by rw [he];exact hl,
     L,by rw [he];exact hL,d₀,by rw [he,hd],
     Eq.mp (congrArg (fun r : Departure s => Flags s.Y r.flight.changes) he.symm) ch,
     z,by rw [he,hz]⟩
  exact (FF'.send (V:=fun _ : Departure s => Point m) (view:=view)
    (c:=c) v EC.arg).relabel (congrArg (fun i => Flow.send i (.arg : Code (Point m) _)) he)

noncomputable def held (u : Fin m → Fin 2) (t : Ticket o) (A : Wire) : Departure s :=
  ⟨u,Visit.flight s.berth.pins (t.view A)⟩

@[macro_inline] def leave
    (u : Fin m → Fin 2) (t : Ticket o)
    (l : Layout s.Y) (v : Exterior.Mail m p) (h : Exterior.Holds (held u t A).flight.ledger v)
    (c : ℕ) :
    FF' (A:=Point m) (V:=fun _ : Departure s => Point m)
      (if (held u t A).legal then .send (held u t A) .arg else .fail)
      view c (2+Catalog.charge m+1+64*(m+1)+1) := by
  refine FF'.charge (Run.step () (64*(m+1))) ⟨le_rfl,rfl⟩ ?_
  refine FF'.byBit (Inbox.allowed l v) (Inbox.permitted h) (fun hh => ?_) (fun _ => ?_)
  · have he := (Inbox.permitted (l:=l) h).mp hh
    have hb := built t.output.receipt.deck.scope
    refine FF'.charge _ ⟨hb.work,Nat.eq_zero_of_le_zero hb.peak⟩ ?_
    exact done u rfl v h he _ (by
        have hr := hb.val
        exact Eq.mp (congrArg (build t.output.receipt.deck.scope).val.Fits
          t.output.receipt.deck.correct) hr) t.output.receipt.deck.scope t.output.receipt.deck.correct
        t.output.receipt.changes _ t.output.receipt.actual
  exact FF'.fail.pad (by omega)

end Movement
end Rank2.UniformForest.Interior
