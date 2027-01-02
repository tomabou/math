import NR15.Flag.AuxRetire

/-! Re-certification of a stored transfer in its current chart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)


open Bundle NR15.Root.Flag
variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {n : ℕ} {X : Packet} {V : Roster.Sheet F} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c : Core J d u addr K₀ tag n X V μ A₀)

    {addr' : Cells d' → ℕ}
    {tag' : L' → ℕ}
    (same : ∀ i, Cloned σ (d i) (d' (I i)))
    (labels : ∀ i, Agreed tag tag' (d i) (d' (I i)))
    (ren : ∀ i, addr' (reindex same i) = addr i)


namespace Core
variable [Nonempty (Wing d u)] (b : View d u addr n V)

def block (V : Roster.Sheet F) (n : ℕ) (μ : Mem ℕ) (A₀ : TagTree.Array) (m : ℕ) :=
  Bundle.emit (Bundle.delivery V n m,μ,A₀)

def Arrived (q : z.Tops → Tagged F (Fin N) L) (K₀ : ChildrenAt z k → ℕ)
    (tag : L → ℕ) (X : Packet) (μ : Mem ℕ) (A₀ : TagTree.Array)
    (b : View d u addr n V) :=
  Receipt d q addr (heavyArms d u) X (block V n μ A₀ (h (R.hub k)).1) n
    (NR15.Root.TF.scale (Fintype.card (Cells d))) K₀ tag b.result

include r in
theorem arrived (a : Arrived q K₀ tag X μ A₀ b) : AtCell x Y s g (R.hub k) b.result :=
  Calendar.post r.own r.sums r.calendar.slice r.calendar.now
    (Calendar.panel r.calendar.data r.calendar.active z r.calendar.calendar)
    r.positive.le a.seen a.rank

include c r in
theorem received (ok : NR15.Root.TF.Sound F J) :
    ∃ b : View d u addr n V, Arrived q K₀ tag X μ A₀ b := by
  obtain ⟨w,φ,t⟩ := c.old.accepted ok r.calendar r.here r.good r.binary c.thick le_rfl
  let e := report r.good r.binary t.valid.correct t.valid.normal t.valid.length
  have m := r.calendar
  obtain ⟨j,y,p₀⟩ := c.arm
  have len : V.1.1 = (d u).n := by rw [← c.ids];exact c.prior.len
  have names : ∀ i, V.1.2 (wireKey d u i) = addr (pole d u i) := by
    rw [← c.ids];exact c.name
  have l := attach (σ:=V) (r:=e) m.data.saved m.data.odd m.calendar.labels.1.forgetful
    ((Calendar.panel m.data m.active z m.calendar).sound m.safe) r.here
    (m.calendar.sound (Calendar.lower m.data m.calendar m.safe))
    m.calendar.labels.1.account r.good y p₀ t.valid (all_arms d u) len names
  let s₀ := revised (r:=e) t.valid (all_arms d u) l (painted r.good r.binary)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨src,pins,w₀,rk⟩ := Calendar.certified (r:=e) m.data m.active m.calendar
    m.safe r.here r.good r.ranks t.accepted.flag s₀
  refine ⟨⟨e,φ,t,l,painted r.good r.binary,fun _ => rfl,fun _ => rfl,src,pins⟩,?_⟩
  exact certify (r:=e) m.data.odd m.calendar.labels.1.forgetful r.good t.valid
    (all_arms d u) l (painted r.good r.binary) (fun _ => rfl) (fun _ => rfl)
    c.inj c.limit (exposed_arms d u) c.prior c.ids t c.trace pins rfl w₀ rk

end Core
end NR15.Flag.Aux

