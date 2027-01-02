import NR15.Tier.TqClear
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
variable {d Q : Fin n → ℤ} {α t : ℤ} {η : Fin n → F} {G : Matrix (Fin n) (Fin n) F}

local notation "fog" => NR53.Repair.pending R d t
local notation "tick" => t+(elapsed x:ℤ)

theorem broad_three {k : H} (a b c : Fin n) (p : R.ofAxis a = k)
    (q : R.ofAxis b = k) (u : R.ofAxis c = k) (e : a ≠ b) (f : b ≠ c) (g : c ≠ a) :
    R.Broad k := by
  by_cases l : a = R.hub k
  · exact ⟨b,c,q,u,fun v => e (l.trans v.symm),fun v => g (v.trans l.symm),f⟩
  by_cases r : b = R.hub k
  · exact ⟨c,a,u,p,fun v => f (r.trans v.symm),l,g⟩
  exact ⟨a,b,p,q,l,r,e⟩

structure Active (w : Look R x P) (s : Fin n) (d : Fin n → ℤ) (t : ℤ) : Prop where
  big : R.Broad (R.ofAxis s)
  hot : w.guide.stage.level s = 2
  inside : ∀ i, shade n x i = true → d i ≤ t → R.ofAxis i = R.ofAxis s

variable {s₀ : Fin n}
theorem Active.fit (a : Active w s₀ d t) (fr : Frame d Q α K η R x t G)
    (sep : Separated d Q K) (m : Timed d Q α η) (neat : Bands.Ordered n x) :
    Fit w (Wedge.home R s₀) fog := by
  have z : Whole R d t := fr.linked.whole
  have o : R.ofAxis (Wedge.home R s₀) = R.ofAxis s₀ := R.own _
  constructor
  · exact congrArg R.hub o
  · rw [o];exact ⟨a.big.two⟩
  · rw [w.guide.hot];change w.res.full (R.ofAxis _)
    rw [o];exact (w.guide.hot _).mp a.hot
  · intro i b e
    exact (z.pins i).mpr (lt_of_not_ge (fun g => e ((a.inside i b g).trans o.symm)))
  · exact (actual_tight D x.1.1 fr.price).island fr.linked.whole
      (fr.contacts.isolated (fr.isolated sep m))
  exact neat

theorem Active.same (a : Active w s₀ d t) (i : Fin n) (e : R.ofAxis i = R.ofAxis s₀) :
    w.peel.hubs.ofAxis i = w.peel.hubs.ofAxis s₀ := by
  have p : w.guide.point i = w.guide.point s₀ := congrArg w.guide.pin e
  have u := (w.guide.joined).mpr p
  have g := (w.guide.hot _).mp a.hot
  have o : w.guide.stage.level i = 2 :=
    (w.guide.hot _).mpr ((w.res.same (w.guide.group.mp p)).mpr g)
  exact Subtype.ext ((intact (w.closed i o)).1.trans
    (u.trans (intact (w.closed s₀ a.hot)).1.symm))

theorem Active.post (a : Active w s₀ d t) :
    Wedge.home ry s₀ = w.guide.point s₀ :=
  (intact (w.closed s₀ a.hot)).1.trans (ite_eq_left ((w.guide.hot _).mp a.hot))

theorem Active.next (a : Active w s₀ d t)
    (guard : ∀ i, shade n x i = true → t < d i → tick < d i)
    (v : Look ry (hopBack x) w.peel.parts) : Active v s₀ d (tick) := by
  refine ⟨?_,w.grows v s₀ a.hot,fun i b e =>
    a.same i (a.inside i b (le_of_not_gt (fun g => not_lt_of_ge e (guard _ b g))))⟩
  obtain ⟨i,j,e,f,g,l,r⟩ := a.big.two
  exact broad_three i j _ (a.same i e) (a.same j f) (a.same _ (R.own _)) r l g.symm

end Pulse
end NR15.Chamber
