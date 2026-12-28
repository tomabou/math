import GMP.Inspect.Even

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}
variable {aux : Type} {cpu : Records.Machine aux} {env : Records.Desk aux} {ℓ ℓ' : Tracks.Ledger G} {Z : Commit.Positions (Row n m)}
  {ids : Array ℕ} {data : Tour.History.Data} {sel : ℕ} {ban : Classes.Ban}

namespace Study
variable {h} (F : h.Study cpu)
variable (diary : B.Diary ℓ) {claim : Posts.Condition (numRows n m)}
  {step : Posts.Step cpu.engine.sys}
  {guide : Short.Guide (B.view false).virtual}

include diary
variable (ver : B.Attests F.store (ℓ.pos ℓ.time) (F.allow B ℓ) guide)

include ver

omit ver diary in
theorem kind (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w) :
    Records.kindOf (B.slipAt r,B.slipAt w) =
      if B.Latched r then 1 else if B.forced r w then 2 else 0 := by
  rw [Records.kindOf,B.force_bit l s same]
  simp [Bag.slipAt]

theorem pair_mode (pass : Posts.Step cpu.engine.sys) (low : (B.view false).initial.Refines D₁)
    (reach : (B.view false).virtual.Reach r w)
    (req : D₁.Request r w) (pos : 0 < h.rank r) :
    Posts.Mode (F.date diary).site D₁ (Records.lift aux (Records.decode 2)) (F.openAt B ℓ) guide r w
      (Records.tag (B.slipAt r,B.slipAt w)) := by
  have same : h.rank r = h.rank w := reach.level
  have l := B.kept_at low req.1
  have s := B.kept_at low req.2.1
  have mates := B.mated reach
  rw [Records.tag,kind l s same,kind s l same.symm]
  by_cases a : B.Latched r
  · by_cases b : B.Latched w
    · rw [ite_eq_left a,ite_eq_left b]
      exact .privatePair req (F.entrance diary pass low s l same.symm (same ▸ pos) a)
        (F.entrance diary pass low l s same pos b)
    rw [ite_eq_left a,ite_eq_right b]
    have mixedCase := F.mixed diary ver pass low s l same.symm (same ▸ pos)
      (fun _ _ g => And.symm (mates _ _ g)) a
    simpa only [decide_eq_true_eq] using Posts.Mode.backward _ req mixedCase
  rw [ite_eq_right a]
  by_cases b : B.Latched w
  · rw [ite_eq_left b]
    simpa only [decide_eq_true_eq] using
      Posts.Mode.forward _ req (F.mixed diary ver pass low l s same pos mates b)
  have nf : ¬ B.forced r w := fun v => b (B.forced_latched v)
  have nr : ¬ B.forced w r := fun v => a (B.forced_latched v)
  rw [ite_eq_right b,ite_eq_right nf,ite_eq_right nr]
  exact .both req (F.pair diary ver low l s reach pos a b)

theorem single_mode (pass : Posts.Step cpu.engine.sys) (low : (B.view false).initial.Refines D₁)
    (ord : guide.ordinary r) (keep : D₁.keep r = true) (pos : 0 < h.rank r) :
    Posts.Mode (F.date diary).site D₁ (Records.lift aux (Records.decode 2)) (F.openAt B ℓ) guide r r
      (Records.tag (B.slipAt r,B.slipAt r)) := by
  have l := B.kept_at low keep
  have nf : ¬B.forced r r := fun v => B.upper_is_open v (B.forced_latched v)
  rw [Records.tag,kind l l rfl]
  by_cases a : B.Latched r
  · rw [ite_eq_left a]
    exact .privateOne rfl (F.entrance diary pass low l l rfl pos a).inside
  rw [ite_eq_right a,ite_eq_right nf]
  rw [ver.ordinary] at ord
  exact .single rfl (F.single diary ver low l l rfl pos (B.supplemental_clear ord))

theorem tests (pass : Posts.Step cpu.engine.sys) :
    Posts.ShortTests (F.date diary).site (cpu.control pass) cpu.extra (F.openAt B ℓ)
      (k+1) guide := by
  refine ⟨rfl,F.repair diary ver,?_,?_,?_⟩
  · intro u low _ i j reach req pos ev
    exact F.even diary low reach req pos ev
  · intro u low _ i ord keep pos ev
    rw [ver.ordinary] at ord
    exact F.unary diary pass low ord keep pos ev
  intro u low _ i j ready pos _ y conf
  change (B.view false).initial.Refines u at low
  cases ready with
  | pair reach req =>
    exact ⟨_,F.choose diary (B.kept_at low req.1) (B.kept_at low req.2.1) reach.level pos conf,
      F.pair_mode diary ver pass low reach req pos⟩
  | one eq ord keep =>
    subst j
    have l := B.kept_at low keep
    exact ⟨_,F.choose diary l l rfl pos conf,F.single_mode diary ver pass low ord keep pos⟩

end Study
end GMP.Panels.FrozenChart
