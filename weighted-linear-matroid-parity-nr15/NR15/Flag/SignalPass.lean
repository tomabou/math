import NR15.Flag.SignalPlan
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




def sourceIndex (d : Bool) (k n : ℕ) := if d then n else k

structure Guests (n : ℕ) (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (T₀ : Mem (Station.Node F N)) (D₀ : Mem (Station.Stroke F N))
    (B' : Mem (Mix.Reg F N)) (Q : Mix.Reg F N) : Prop where
  side : ∀ i < n, (D₀ i).side ≤ Q
  types : ∀ i < n, ∀ c j w, B' i c j w →
    Q c j w ∨ ∃ a ∈ (T₀ n).chart.dom, uid a = j ∧ Beam.want s c a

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

include a₁

theorem residents (k) (u : k ≤ end₁)
    (short : Mix.Same a₁' (Mix.Pack.shelf (k,pack₁))) :
    Mix.Indexed (Mix.union (allRows v) a₁') (reg₀ k) := by
  have r := a₁.book
  have e : (seq₀ k).dom = (T₀ end₁).chart.dom := r.sequence.physical.final_size u
  apply (short.add (allRows v)).indexed
  change Mix.Indexed (Mix.owners (allRows v) k pack₁)
    (Mix.physical s uid (seq₀ k) ⊔ Mix.cabinet pack₁ (Station.Node.arms ∘ T₀) k)
  refine Mix.owners_indexed ?_ ?_ r.sequence.stay (r.sequence.flags true)
    (r.sequence.flags false) u
  · rw [e];exact r.rows
  intro i h j _ y
  have a := r.reserve.control a₁.index.external
  exact a.physical j (y.symm ▸ a.live u h)

theorem each (d : Bool) :
    Mix.Indexed (transfer v d).1 (reg₀ (sourceIndex d entry₁ end₁)) ∧
    Mix.Indexed (transfer v d).2 (reg₀ (sourceIndex (!d) entry₁ end₁)) := by
  have b := a₁.residents entry₁ a₁.moves.le a₁.short
  have c := a₁.residents end₁ le_rfl a₁.book.same
  cases d
  · exact ⟨b,c⟩
  exact ⟨c,b⟩

theorem probe_records : Mix.Records (probes v) pool₀ := by
  rw [probes,span,a₁.fields.1]
  exact Ramp.Rack.records fun i h => a₁.index.records _ (by have := a₁.moves;omega)

theorem probe_le : inc₀ ≤ pool₀ := by
  rintro c j v₁ ⟨t,r,m,h⟩
  refine ⟨t-entry₁,by omega,?_⟩
  rw [Nat.add_sub_of_le r]
  exact a₁.arrive t m c j v₁ ⟨t,le_rfl,Nat.lt_succ_self _,h⟩

include extra

theorem side_in (i) (u : entry₁ ≤ i) (b : i < end₁) : (D₀ i).side ≤ attend₀ := by
  intro c j w m
  exact ⟨a₁.probe_le _ _ _ ⟨i,u,b,.inl m⟩,extra.side i b c j w m⟩

theorem forwarding : inc₀ ≤ reg₀ entry₁ ⊔ attend₀ := by
  rintro c j v₁ ⟨t,u,h,b|⟨i,r,l,rfl,y,rfl⟩⟩
  · exact .inr (a₁.side_in extra _ u h _ _ _ b)
  have a := a₁.book.sequence.physical
  refine .inl (.inl ⟨i,?_,rfl,y,a.dormant u h l r⟩)
  change i ∈ (seq₀ entry₁).dom
  have m : (seq₀ entry₁).dom = (T₀ end₁).chart.dom := a.final_size a₁.moves.le
  rw [m]
  exact a.growth h le_rfl ((a₁.book.sequence.step t h).phase.dom ▸ r)

theorem loaded :
    Mix.Records read₀ loaded₀ := by
  have u : inAt₀ ≤ end₁ := by unfold sourceIndex;split;exact le_rfl;exact a₁.moves.le
  have y := (a₁.each dir).1.records
  intro c j
  rw [Mix.union_mem,y,a₁.probe_records]
  constructor
  · rintro (⟨w,e⟩|⟨w,i,h,e⟩)
    · exact ⟨_,Or.inl e⟩
    have b : entry₁+i < end₁ := by omega
    rcases extra.types _ b _ _ _ e with d|⟨a,r,rfl,f⟩
    · exact ⟨_,.inr ⟨⟨i,h,e⟩,d⟩⟩
    have l : (seq₀ inAt₀).dom = (T₀ end₁).chart.dom := a₁.book.sequence.physical.final_size u
    exact ⟨_,.inl (.inl ⟨a,l.symm ▸ r,rfl,f,rfl⟩)⟩
  rintro ⟨w,e|⟨h,_⟩⟩
  · exact .inl ⟨w,e⟩
  exact .inr ⟨w,h⟩

end Passage
end Signal
end NR15.Flag.Aux.Vessel
