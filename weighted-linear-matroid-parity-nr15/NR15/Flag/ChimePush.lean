import NR15.Flag.ChimeMake
import NR15.Root.MdFolioRecord
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt Lens
variable [NeZero n] {ψ : Fin n → Bool} {w : Set (Fin n) → Bool → Prop}
  {a : ℕ} {r₀ : Option ℕ} {h : Shelf F} {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
variable {rel : Fin n → Fin n → Prop} {P : Parent F (vertices I) n o rel}
    {start : vertices I → ℕ} {entries : vertices I → Act F n}
    {g u v : Part F n} {tickets : vertices I → Ticket F n}
    {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
    {log : Binder F} {t M₀ : ℕ} {G : Grid F}

theorem push_timed
    (w₀ : loaded z r g.shape v.shape I v.owner v.fees v.endFee v.offer v.op tickets)
    (w₁ : Silent (orderTag n (z.coldTape r)) v.owner v.fees (signs (z.tone n))
      (tree v.shape I) start (wait v.shape I) tickets 0 u.shape univ u.offer u.op)
    (e₁ : P.pieces = tree v.shape I)
    (cc : u.chart = z.coldTape r)
    (cold : NR15.Root.Cargo.Reserve P start stub N H a b M₀ u active flags)
    (st : P.now g.shape g.owner g.fees (signs g.bits) log t entries)
    (hot : g.Valid) :
    Timed P start u g entries (spanTime u.chart) := by
  have m₁ := hot.tape.clean.build.separate
  refine ⟨cold.sites,st.2.1,cold.tone.symm,m₁,fun _ _ _ => rfl,?_⟩
  intro j
  obtain ⟨l,α,s,y⟩ := st.2.1.hit j
  have s₁ := (w₀.layout.every (mem_univ j)).2.2
  have x : P.base.axis j ∈ (tree v.shape I j).full.zone := by
    change P.base.axis j ∈ (tree v.shape I j).zone
    rw [← e₁,P.data.zone]
    exact P.base.mem _
  obtain ⟨rfl,_⟩ := Ledger.site_unique m₁ s s₁ ((y.zone _).mp (P.base.mem j)) x
  refine ⟨_,α,s,y,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩ := w₁.find (mem_univ j)
  rw [cc,post,e₁]
  exact congrArg Int.toNat q.time

theorem split_parent
    (y : Lens.Ready z r g.shape v.shape I v.owner v.fees v.endFee v.offer v.op)
    (cc : u.chart = z.coldTape r) (cv : v.chart = z.tape)
    (bg : g.bits = z.tone n) (bu : u.bits = z.tone n) (bv : v.bits = z.tone n)
    (eq : g.actual = showcase n N H a b M₀ z r v.z v.cuts v.index G)
    (sh : Weave.Shadow (z.tone n) (z.activeTape r) (z.tone n) g.chart)
    (x : Option ℕ) (i : Fin n) :
    amount n v.chart v.bits (tax N H x v.bits) i =
      amount n g.chart g.bits (tax N H x g.bits) i +
      ∑ k ∈ range u.chart.1, applied u (spanTime u.chart) N H x i k := by
  have h₁ : amount n (z.activeTape r) (z.tone n) (tax N H x (z.tone n)) i =
      amount n g.chart (z.tone n) (tax N H x (z.tone n)) i :=
    paid sh (fun _ h => shown_time eq h)
  rw [cv,bv,divide y,h₁,bg]
  apply congrArg (_ + ·)
  rw [← cc,← bu]
  rfl

theorem push
    (y : Lens.Ready z r g.shape v.shape I v.owner v.fees v.endFee v.offer v.op)
    (w₀ : loaded z r g.shape v.shape I v.owner v.fees v.endFee v.offer v.op tickets)
    (w₁ : Silent (orderTag n (z.coldTape r)) v.owner v.fees (signs (z.tone n))
      (tree v.shape I) start (wait v.shape I) tickets 0 u.shape univ u.offer u.op)
    (e₁ : P.pieces = tree v.shape I) (e₂ : P.origin = v.shape) (e₃ : P.axis = v.owner)
    (cc : u.chart = z.coldTape r) (cv : v.chart = z.tape)
    (bg : g.bits = z.tone n) (bu : u.bits = z.tone n) (bv : v.bits = z.tone n)
    (eq : g.actual = showcase n N H a b M₀ z r v.z v.cuts v.index G)
    (sh : Weave.Shadow (z.tone n) (z.activeTape r) (z.tone n) g.chart)
    (cold : NR15.Root.Cargo.Reserve P start stub N H a b M₀ u active flags)
    (st : P.now g.shape g.owner g.fees (signs g.bits) log t entries)
    (hot : g.Valid) (parent : v.Valid) :
    Link N H u g v (credit P start u N H) := by
  have q := push_timed w₀ w₁ e₁ cc cold st hot
  have y₀ : Covers P.pieces v.shape := e₂ ▸ P.cover
  refine q.build cold y₀ parent.tape.clean.build.separate
    (fun _ _ t => t.positive hot.tape.clean.build) ?_ (split_parent y cc cv bg bu bv eq sh)
  intro l α e i h
  rw [bv,bu,cold.owner,e₃]

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
