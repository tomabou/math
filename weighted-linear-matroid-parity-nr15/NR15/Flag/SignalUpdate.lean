import NR15.Flag.SignalPass
import NR15.Flag.Signal
import NR15.Flag.VesselFinal
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}


namespace Signal


variable {B' : Mem (Mix.Reg F N)} {uid : Fin N → ℕ}
    {T₀ : Mem (Station.Node F N)} {D₀ : Mem (Station.Stroke F N)}
    {v : Plan F} {dir : Bool}
local notation "end₁" => (Ridge.finish p q)
local notation "rows₁" => (Ridge.rows p q)
local notation "entry₁" => (Signal.openAt v)
local notation "length₁" => (end₁-entry₁)
local notation "tape₁" => (Prod.fst (Prod.fst (Prod.snd (Prod.snd (Prod.fst v)))))
local notation "list₁" => (Prod.fst (Prod.snd (Prod.fst (Prod.fst v))))
local notation "pack₁" => (Station.Node.list ∘ T₀)
local notation "time₁" => ((Liner.rate K R h S p q : ℕ):ℝ)




namespace Passage
variable (a₁ : Passage δ p q K R h S L J l s uid T₀ D₀ B' v)
  (extra : Guests (Ridge.finish p q) s uid T₀ D₀ B' Q)
  {c : Bool} {w : Fin N → F} {a₁' : Mix.Shelf}
local notation "seq₀" => (Beam.fill (Station.Stroke.start ∘ D₀) (Station.Node.chart (T₀ end₁)) end₁)
local notation "reg₀" => (registry s uid end₁ T₀ D₀)
local notation "pool₀" => (Ramp.Rack.scope B' entry₁ length₁)
local notation "attend₀" => (pool₀ ⊓ Q)
local notation "inc₀" => (Moor.incoming s uid T₀ D₀ entry₁ end₁)
local notation "inAt₀" => (sourceIndex dir entry₁ end₁)
local notation "outAt₀" => (sourceIndex (!dir) entry₁ end₁)
local notation "loaded₀" => (reg₀ inAt₀ ⊔ attend₀)
local notation "read₀" => (Mix.union (Prod.fst (transfer v dir)) (probes v))


variable {P' U₀ : Mix.Reg F N} {M' : Mix.Shelf} {B₀ : Mix.Form F N}
local notation "bill₀" => (Ramp.Public.fare δ K R h S L p q (Ramp.law D₀) entry₁ length₁)
local notation "input₀" => ((v,dir,(M₀,M'),G) : Job F)
local notation "prepared₀" => (draft input₀)
local notation "issued₀" => (twice prepared₀)

include a₁ extra
theorem update
    (room : ∀ c, (Mix.get M₀ c).1 ≤ S*Cloth.width K R c)
    (room' : ∀ c, (Mix.get M' c).1 ≤ S*Cloth.width K R c)
    (ok : Mix.Orderly M₀) (ok' : Mix.Orderly M')
    (ia : Mix.Indexed M₀ P) (ib : Mix.Indexed M' P')
    (valid : Mix.consistent P)
    (scope : reg₀ inAt₀ ≤ P) (add : Q ≤ P)
    (keep : U₀ ≤ P) (finish : P' ≤ U₀ ⊔ reg₀ outAt₀)
    (free : Mix.Away U₀ (transfer v dir).2)
    (old : Mix.Covers B₀ P P G) :
    done δ input₀ issued₀ (max time₁ bill₀) ∧ Mix.Covers B₀ P' P' issued₀ := by
  have sub : loaded₀ ≤ P := sup_le scope (le_trans inf_le_right add)
  have inputs : Mix.Indexed read₀ loaded₀ := (a₁.loaded extra).indexed
    (fun c d i u w h m => valid _ _ _ _ _ (sub _ _ _ h) (sub _ _ _ m))
  have endAt : entry₁+length₁ = end₁ := Nat.add_sub_of_le a₁.moves.le
  have transfer_ok : twoCost δ prepared₀ bill₀ ∧ Mix.Covers B₀ P' P' issued₀ := by
    unfold draft
    dsimp only
    rw [a₁.asks]
    cases dir
    · have inc : Moor.incoming s uid T₀ D₀ entry₁ (entry₁+length₁) ≤
          reg₀ entry₁ ⊔ attend₀ := by rw [endAt];exact a₁.forwarding extra
      exact Ramp.Public.double (dir:=false) a₁.cost a₁.book a₁.height a₁.index.external
        inc endAt room room' (a₁.target false) (a₁.source false) ok ok' ia ib
        (a₁.each false).2 inputs ((Moor.included a₁.book.sequence a₁.moves.le).trans le_sup_left)
        (Ramp.Public.atFinish a₁.book).le sub keep finish free old
    have side : ∀ i, entry₁ ≤ i → i < end₁ → (D₀ i).side ≤ reg₀ end₁ ⊔ attend₀ :=
      fun i u b => (a₁.side_in extra i u b).trans le_sup_right
    exact Ramp.Public.rewind a₁.cost a₁.book a₁.height a₁.index.external side endAt
      room room' (a₁.target true) (a₁.source true) ok ok' ia ib (a₁.each true).2 inputs
      ((Ramp.Public.atFinish a₁.book).ge.trans le_sup_left) le_rfl sub keep finish free old
  exact ⟨⟨⟨_,le_max_left _ _,a₁.rate⟩,⟨_,le_max_right _ _,transfer_ok.1⟩,rfl⟩,transfer_ok.2⟩
end Passage
end Signal
end NR15.Flag.Aux.Vessel

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}

variable (env : Atlas δ C A r pay s V ξ σ τ code t₀ pick E Ψ alt R h S L J l clock₀)
    (ready₁ : Supply a p q V s E Ψ ξ Y₀ P Q code t₀ z₀ Z cut L₀)
    (first : Beat p q q₀ false 0)
    (skiff : Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q seed)
    (clear : Mix.Away P (Mix.armShelf seed.packet))
    (index₀ : Mix.Indexed M₀ P)
    (valid : Mix.consistent P)
    (old : Mix.Covers (Wedge.Form.val (matrixForm alt)) P P G)

local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "first₀" => (Sail.sailing a z₀ aim₀ q₀)
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)
local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "crew₀" => (Sail.peers p q s E ξ Q Y₀ agenda₀ pick)
local notation "list₀" => (Sail.listing survey₀)
local notation "form₀" => (Wedge.Form.val (matrixForm alt))
local notation "table₁" => (Mix.armShelf (Chamber.Cell.packet seed))
local notation "alias₁" => (cargo E seed)
local notation "join₁" => (Mix.union M₀ table₁)
local notation "pre₁" => (P ⊔ alias₁)
local notation "key₁" => (Splice.mark first₀)
local notation "aud₁" => (Splice.audience (Fold.book x,Fin.val q₀))
local notation "tests₁" => (Mix.Relabel.tests aud₁ table₁ key₁ L₀)
local notation "cover₁" => (Mix.Relabel.copy M₀ table₁ key₁ G)
local notation "new₁" => (Ramp.refill p q (Prod.fst code) t₀ 0 E seed)
local notation "stand₁" => (resting (Chamber.Cell.pivot seed) new₁)
local notation "inv₁" =>
  (Inv C A r pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z L₂ seed J l header₀)

variable {d c : Bool} {v : Fin N → F}
variable {T₀ : Mem (Station.Node F N)} {D₀ : Mem (Station.Stroke F N)}
    {x₀ : State F}
    (init₁ : T₀ 0 = Ramp.refill p q code.1 t₀ 0 E seed)
local notation "all₁" => (Ramp.Rack.scope crew₀ 0 (Ridge.finish p q))
local notation "start₁" => ((header₀,live z₀ Z tests₁ seed,startup F (Chamber.Cell.packet seed)) : State F)
local notation "end₁" => (Ridge.finish p q)
local notation "length₁" => (Ridge.finish p q - t)
local notation "work₁" => (Cascade.Solve (act C δ) (Ramp.Bridge.move view δ))
local notation "cut₁" => (Ramp.toll δ (Prod.fst code) R h S L p q (Ramp.law D₀) 0 t length₁)
local notation "full₁" => (Ramp.price δ (Prod.fst code) R h S L p q)
local notation "depth₁" => (logFactor (S*h)+1)
local notation "request₁" => (((t,length₁,G),x₀) : Task F)



open NR15.Flag.Ordered.Pale
variable {D : Station.Stroke F N} {W₀ W₁ : Chamber.Cell F N m}
   {B B₁ : TagTree.Array} {u : Note F} {c₁ : Bool}
   {H : Mem Card} {w₀ : Cassette.Record F}
   {X₀ : Mem (Chamber.Cell F N m)} {L₁ : Grid F} {B' : Mem (Mix.Reg F N)}


local notation "after₁" => (X₀ end₁)
local notation "state₁" => ((header₀,live H B L₁ after₁,w₀) : State F)
local notation "tour₁" => ((t,Sail.plan (Ridge.index x,Fin.val q),Prod.snd w₀) : Signal.Tour F)
local notation "args₁" => ((state₁,t,Signal.seen tour₁) : Signal.Plan F)
variable (pos₁ : Position C A r pay s V ξ code t₀ pick E Ψ q
      (Sail.peers p q s E ξ Q Y₀ ((Ridge.index x,σ,τ,code),a,z₀,ξ,Level.count x) pick)
      cut z₀ Z L₂ seed J l (Ridge.finish p q) T₀ D₀ X₀ H B L₁ w₀)
    (partial₁ : t < Ridge.finish p q)

include pos₁ in
theorem terminal_area : (T₀ end₁).chart.dom = ↑(Fold.Body p q) := by
  rw [pos₁.index];exact final_area (terminal pos₁).1

include env ready₁ pos₁

set_option maxHeartbeats 500000 in
theorem Atlas.externals (i : ℕ) (h : i < end₁) :
    (D₀ i).side ≤ Q := by
  obtain ⟨q₁,d,g⟩ := exists_beat h
  obtain ⟨W,Z',Z'',v,_⟩ := pos₁.log.saved i h _ _ g
  have m := v.issued
  cases d
  · obtain ⟨u,_⟩ := m
    obtain ⟨U,H',f',D',R',p',h',P',T',z,q',k',b,d,w,θ,t,c,best,mounted,shape,
      _,_,_,_,_,_,_,W',X,_,_,_,_,sides,_⟩ := u
    have e := Bottom.arm_records (X:=X) (E:=E) r c shape.chosen
      (fun l _ => (mounted l).stores.toStores)
    have supplies (r₁) (ch : Fold.Child p q₁ r₁) (l : rank p r₁ < rank p q₁)
        (u j) (v : j ∈ Bundle.pool (inventory (note w₀.2 i) r₁.val).1 u) :
        ∃ y, Q u j y := by
      have l₁ : rank p r₁ < rank p q := l.trans_eq g.sub.2.1.symm
      rw [pos₁.ledgers i h _ g _ l₁] at v
      obtain ⟨y,k,_⟩ := ready₁.welcome.sides _ g.sub r₁ ch l₁ u j v
      exact ⟨_,k⟩
    have a := Bottom.stocked_inside r env.dye c best shape.chosen (fun l _ => mounted l)
      (Q₀:=Q) (fun c i r w => (ready₁.welcome.raw _ g.sub c i r w).imp (fun _ a => a.1)) supplies
    intro c' j w' m'
    have b := pos₁.course.arrivals i h c' j w' ⟨i,le_rfl,Nat.lt_succ_self _,.inl m'⟩
    rw [sides] at m'
    obtain ⟨_,h'⟩ := a _ _ (e.here m')
    obtain ⟨_,s⟩ := (env.rota ready₁).admissible i h
    rcases s _ _ _ b with ⟨j',_,r',_⟩|k
    · exact (ready₁.clean.apart _ _ _ h' j' r').elim
    exact k
  obtain ⟨_,_,_,_,_,_,e⟩ := m
  rw [e]
  exact bot_le

theorem Atlas.guests : Signal.Guests end₁ s uid₀ T₀ D₀ crew₀ Q := by
  refine ⟨env.externals ready₁ pos₁,?_⟩
  intro i h c j w y
  have k := env.rota ready₁
  obtain ⟨_,e⟩ := k.admissible i h
  rcases e _ _ _ y with ⟨a,g,rfl,w,rfl⟩|b
  · refine .inr ⟨a,?_,rfl,w⟩
    rw [terminal_area pos₁]
    have t := region_le k.linked (show i+1 ≤ end₁ from h) (mem_sdiff.mp g).1
    rw [Ridge.region,if_neg (lt_irrefl _)] at t
    exact t
  exact .inl b

include partial₁
theorem Atlas.passage :
    Signal.Passage δ p q code.1 R h S L J l s uid₀ T₀ D₀ crew₀ args₁ :=
  ⟨env.means,env.height q,pos₁.course.stored (positive p q),
    (env.rota ready₁).directory env.means,(env.signal pos₁ partial₁).2,
    pos₁.course.arrivals,⟨Sail.last,rfl,rfl⟩,partial₁⟩

end NR15.Flag.Aux.Vessel
