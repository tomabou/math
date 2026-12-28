import GMP.Inspect.Check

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

theorem basic (pass : Posts.Step cpu.engine.sys) (low : (B.view false).initial.Refines D₁)
    (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (even : (h.rank r-1)%2 = 0) (forced : B.forced r w) :
    Posts.BasicSearch (F.date diary).site D₁ (Records.lift aux (Records.decode 2)) (B.view false).virtual r w := by
  refine ⟨forced,B.one_color low (B.forced_latched forced),?_,?_⟩
  · exact Posts.witness (i := r) (j := w) (sel := 1) (A := (B.view false).virtual)
      (F.exact_test (step := pass) diary (B.query_first low l s same pos forced) (.inl even))
  intro a _ nz
  exact Posts.witness (i := r) (j := w) (sel := 0) (A := (B.view false).virtual)
    (F.exact_test (step := pass) diary (B.query_outside low l s same pos forced nz) (.inl even))

theorem even (low : (B.view false).initial.Refines D₁) (reach : (B.view false).virtual.Reach r w)
    (req : D₁.Request r w) (pos : 0 < h.rank r) (ev : (h.rank r-1)%2 = 0) :
    Posts.Classified (F.date diary).site D₁ (cpu.control step) (B.view false).virtual r w := by
  have l := B.kept_at low req.1
  have s := B.kept_at low req.2.1
  have same : h.rank r = h.rank w := reach.level
  intro y ok
  refine ⟨_,F.route diary l s same pos ok,?_⟩
  by_cases a : B.forced r w
  · rw [show B.verdict r w = (true,false) by simp [Bag.verdict,Bands.classify,a]]
    exact F.basic diary step low l s same pos ev a
  by_cases b : B.forced w r
  · rw [show B.verdict r w = (true,true) by simp [Bag.verdict,Bands.classify,a,b]]
    exact F.basic diary step low s l same.symm (same ▸ pos) (same ▸ ev) b
  rw [show B.verdict r w = (false,false) by simp [Bag.verdict,Bands.classify,a,b]]
  change Posts.FullSearch _ _ _ _ _ _
  intro sel le ban
  have ask := B.query_ordinary low l s same pos (B.mated reach) a b le ban
  refine ⟨B.purpose r w sel,?_,F.exact_test (step := step) diary ask (.inl ev)⟩
  exact (B.request_target (sel := sel) (r := r) (w := w) low).imp_right
    (fun z => z.resolve_right (by omega))

omit diary in
theorem unary_call (low : (B.view false).initial.Refines D₁)
    (l : B.sense false r) (pos : 0 < h.rank r) (clear : B.Clear r)
    (ban : Classes.Ban) : B.Inquiry false D₁ r r 0 ban :=
  ⟨low,l,l,rfl,pos,by decide,fun _ => B.clear_call low l clear ban,fun e => (e rfl).elim⟩

theorem unary (pass : Posts.Step cpu.engine.sys) (low : (B.view false).initial.Refines D₁)
    (ord : Scene.supplemental h r) (keep : D₁.keep r = true)
    (pos : 0 < h.rank r) (ev : (h.rank r-1)%2 = 0) :
    Posts.BasicAccess (F.date diary).site D₁ (Records.lift aux (Records.decode 2)) (B.view false).virtual r r
      0 Dispatch.free ((B.view false).virtual.A r) :=
  Posts.witness (i := r) (j := r) (sel := 0) (A := (B.view false).virtual)
    (F.exact_test (step := pass) diary
      (unary_call low (B.kept_at low keep) pos (B.supplemental_clear ord) _) (.inl ev))

end Study
end GMP.Panels.FrozenChart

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

theorem single (low : (B.view false).initial.Refines D₁)
    (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (clear : B.Clear r) :
    Posts.OneSearch (F.date diary).site D₁ (Records.lift aux (Records.decode 2)) (F.openAt B ℓ) guide r w 0 := by
  intro ban
  have msg : B.Inquiry false D₁ r w 0 ban :=
    ⟨low,l,s,same,pos,by decide,fun _ => B.clear_call low l clear ban,fun e => (e rfl).elim⟩
  exact F.inspect diary msg (ver.single F.lib F.stored diary.today msg (.inl ⟨rfl,clear⟩))

theorem pair (low : (B.view false).initial.Refines D₁)
    (l : B.sense false r) (s : B.sense false w) (reach : (B.view false).virtual.Reach r w)
    (pos : 0 < h.rank r) (a : ¬B.Latched r) (b : ¬B.Latched w) :
    Posts.TwoSearch (F.date diary).site D₁ (Records.lift aux (Records.decode 2)) (F.openAt B ℓ) guide r w := by
  have same : h.rank r = h.rank w := reach.level
  have mates := B.mated reach
  have nf : ¬ B.forced r w := fun v => b (B.forced_latched v)
  have nr : ¬ B.forced w r := fun v => a (B.forced_latched v)
  have c := B.protected_column mates nf
  have d := B.protected_column (fun _ _ g => And.symm (mates _ _ g)) nr
  refine ⟨?_,F.single diary ver low l s same pos c,?_,?_⟩
  · rw [ver.ordinary]
    exact fun _ hit => B.ordinary_below c hit
  · intro ban
    have msg := B.query_ordinary low l s same pos mates nf nr (show 1 ≤ 2 by decide) ban
    exact F.inspect diary msg (ver.single F.lib F.stored diary.today msg (.inr ⟨rfl,d⟩))
  have msg := B.query_ordinary low l s same pos mates nf nr (le_refl 2) Dispatch.free
  have id : B.purpose r w 2 = 2 := by simp [Bag.purpose,Bands.select,a,b]
  have result := F.inspect diary msg (ver.joint F.lib F.stored diary.today msg reach id c d)
  rw [Bag.wanted,id] at result
  exact result

omit ver in
theorem entrance (pass : Posts.Step cpu.engine.sys)
    (low : (B.view false).initial.Refines D₁) (l : B.sense false r) (s : B.sense false w)
    (same : h.rank r = h.rank w) (pos : 0 < h.rank r) (latched : B.Latched w) :
    Posts.Entrance (F.date diary).site D₁ (Records.lift aux (Records.decode 2)) (B.view false).virtual r w := by
  have clear := B.low_companion (show h.rank w = h.rank w-1+1 by omega) latched
  have msg : B.Inquiry false D₁ r w 3 Dispatch.free :=
    ⟨low,l,s,same,pos,by decide,fun e => (e rfl).elim,fun _ => B.clear_call low s clear _⟩
  exact ⟨Posts.witness (i := r) (j := w) (sel := 1) (A := (B.view false).virtual)
    (F.exact_test (step := pass) diary msg (.inr ⟨rfl,latched⟩)),B.one_color low latched⟩

theorem mixed (pass : Posts.Step cpu.engine.sys) (low : (B.view false).initial.Refines D₁)
    (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (mates : B.Mated r w) (b : B.Latched w) :
    Posts.Mixed (F.date diary).site D₁ (Records.lift aux (Records.decode 2)) (F.openAt B ℓ) guide r w
      (decide (B.forced r w)) := by
  refine ⟨F.entrance diary pass low l s same pos b,?_,?_⟩
  · intro z
    have forced := of_decide_eq_true z
    refine ⟨forced,?_⟩
    intro a keep nz
    have msg := B.query_outside low l s same pos forced nz
    exact F.inspect diary msg (ver.masked F.lib F.stored diary.today msg forced nz)
  intro z
  exact F.single diary ver low l s same pos (B.protected_column mates (of_decide_eq_false z))

end Study
end GMP.Panels.FrozenChart
