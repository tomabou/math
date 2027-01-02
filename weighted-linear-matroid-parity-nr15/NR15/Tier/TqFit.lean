import NR15.Tier.TqOutside
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}
open NR53.Repair
variable {K : Matrix (Fin n) (Fin n) F} {σ : Option (Fin n × Fin n)}
  {f : Fin n → F}
local notation "px" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "py" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst (hopBack x)))))
local notation "rx" => startHubs R (Prod.fst (Prod.fst x))
local notation "ry" => w.peel.hubs

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))

namespace Pulse
open NR53.Phys.Uncut
local notation "cx" => eqRow D (Prod.fst (Prod.fst x))
local notation "bx" => Family.B (trimmed D (Prod.snd (Prod.fst (Prod.fst (Prod.fst x)))))

open Stages
variable {boss : Fin n} {shadow : H → Prop}
set_option maxHeartbeats 600000

structure Fit (w : Look R x P) (h : Fin n) (shadow : H → Prop) : Prop where
  head : Wedge.home R h = h
  big : (startHubs R x.1.1).Broad (R.ofAxis h)
  hot : w.guide.stage.level h = 2
  pending : ∀ i, shade n x i = true → ¬ InCore R h i → shadow (R.ofAxis i)
  island : Island (startHubs R x.1.1) shadow
  neat : Bands.Ordered n x

theorem Fit.black (v : Fit w h shadow) (i : Fin n) (l : shade n x i = true)
    (a : ¬w.res.dark (R.ofAxis i)) : InCore R h i :=
  by_contra fun e => a (v.island.dark w.guide (v.pending _ l e))

theorem Fit.core (v : Fit w h shadow) : Core w.guide (shade n x) h :=
  ⟨v.head,(w.guide.hot _).mp v.hot,(above w.state).1,(above w.state).2,
    v.black,separate w v.black,visible w,w.prefer⟩

theorem Fit.noRow (v : Fit w h shadow) {l : H} (a : Carrier rx l) :
    ¬shadow l := by
  obtain ⟨i,rfl,t⟩ := a
  exact fun e => t (v.island.invisible i e)

theorem Fit.zone (v : Fit w h shadow) : Petal.Range rx (shade n x) h := by
  refine ⟨(above w.state).1,?_,?_⟩
  · intro k e a
    let l := R.hub k
    have o : R.ofAxis l = k := R.own k
    have r : ¬ InCore R h l := fun u => e (o.symm.trans u)
    have y : White rx (shade n x) l := by
      intro i b
      have c : R.ofAxis i = k := b.trans o
      refine Bool.eq_false_iff.mpr (fun g => v.noRow a ?_)
      rw [← c]
      exact v.pending i g (fun u => e (c.symm.trans u))
    obtain ⟨i,j,q,g⟩ := exterior w.state v.neat l r y
    refine ⟨_,_,q,?_⟩
    rcases g with b|b
    · exact (congrArg R.ofAxis b.symm).trans o
    exact q.right.symm.trans ((congrArg R.ofAxis b.symm).trans o)
  intro k f e i a
  have g := v.island.separate i k (v.noRow a) (v.pending k f e)
  change bx k i = 0
  change bx i k = 0 at g
  rw [(trimmed D x.1.1.1.2).form.entry]
  exact (congrArg Neg.neg g).trans neg_zero

theorem Fit.inGroup (v : Fit w h shadow) (j : Fin n)
    (e : j ∈ w.guide.stage.groupAt h) (r : w.dye j = true) : R.ofAxis j = R.ofAxis h := by
  apply v.black _ r
  have y := w.guide.stage.member.mp e
  have t := w.guide.joined.mp y
  exact fun g => w.res.inactive g ((w.res.same (w.guide.group.mp t)).mpr v.core.live)

theorem Fit.ready (v : Fit w h shadow) : Ready w (shade n x) h := by
  refine ⟨v.core,v.zone,fun r => ?_⟩
  have z := w.retain v.neat h v.hot v.big v.inGroup
  rw [v.head,show w.guide.stage.pin h = w.guide.point h from ite_eq_left v.core.live] at z
  obtain ⟨t,q⟩ := z.resolve_left (Ne.symm r)
  exact fun e => Bool.false_ne_true (q.symm.trans (e.trans t))

theorem Fit.handle (v : Fit w h shadow) (a : w.guide.point h = h) :
    ∃ σ, Handle rx (shade n x) h σ := by
  obtain ⟨i,_,y,_,b,_⟩ := v.big.two
  exact Handle.start v.core v.zone (show InCore rx h i from y)
    (fun e => b (e.trans v.head.symm)) a

end Pulse
end NR15.Chamber

