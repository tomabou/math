import FastLDMI.Global.Slate.Packet

/-! # An adaptive reference step with its complete bill -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}

    {R₀ R₁ : Register V W K} {p : Plan V W K}
    {S : Finset ℕ} {raw : W → V} {X' : Matrix W V K}


variable {solver : Solver K}
    (a₀ : Prepared v γ d C h x φ l₀ p)
    (br : Branch P (inside C) h q M l₀ φ x L)
    (sw : Stock γ d) (sc : Press.CoversAll S V)
    (hw : v.len ≤ ω.len)
    (alt : Alt P.mat) (hon : Honest P) (ev : EvenLegal P)
    (rd : Badge.Ready P (inside C) x L X) (ch : Reads γ H C x.m X R₀)
    (vis : Visible C d.real X' X)
    (sol : Works v.len γ solver)
include a₀ br sw sc hw alt hon ev rd ch vis sol

theorem emitter_ok :
    (emitter v ω solver (packet d P X' p) R₀).Ensures
      (Built γ (H+1) S d C h p.child p.sheet.pool x φ l₀ X R₀)
      (price ω.len γ H C.card (C.card - (part C x.m p.child).card)) := by
  have f : Heavy.Solves (solver p.n) γ := sol _ (a₀.positive br)
    (by rw [a₀.amount,Axis.length_eq]; exact card_le_univ _)
  have b : Branch P (inside C) h q M p.sheet.len p.sheet.φ p.sheet.x L := by
    rw [a₀.data.len,a₀.data.fan,a₀.data.scope];exact br
  have r : Badge.Ready P (inside C) p.sheet.x L X := by rw [a₀.data.scope];exact rd
  have y := load_ok v p.sheet.x.q p.root ch
  rw [← a₀.choices,← a₀.data.scope] at y
  unfold emitter packet emitAt
  apply Ensures.mono
  · apply Pulse.fixed (x:=p) rfl (le_refl 2)
    apply Pulse.fixed (x:=packets P X' d.real p.sheet.e p.sheet.side) rfl (le_refl 2)
    apply local_read;apply local_read;apply local_read;apply local_read;apply local_read;apply local_read
    apply y.then_do
    intro Z z
    apply (accept_ok a₀.good b r alt hon ev z vis f (fin p.n) v ω hw).then_do
    intro t g
    obtain ⟨Y,s,op,u,p₁,src,F₁,m⟩ := g
    apply (insertGift_ok p R₀ t).post
    intro out h'
    have n := m.layer a₀.good sc sw.back r.contained
    rw [a₀.data.scope,a₀.data.fan,a₀.data.len,a₀.data.top] at n
    rw [a₀.amount,a₀.name] at h'
    exact ⟨Y,t,n,h'⟩
  rw [price,a₀.width];omega

end
end FastLDMI.Global.Slate
