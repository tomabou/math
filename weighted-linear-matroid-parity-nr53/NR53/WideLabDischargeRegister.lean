import NR53.WideLabDischargeTimed
import NR53.WideLabCartonCalls
import NR53.LapwingThawSource
import NR53.InitLabPeriodSightRows
import NR53.LapwingRecordRows
import NR53.LapwingShelfSetup

/-! The return procedure ignores the old stack pointer after the report has been selected. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}
variable {y₁ : Reentry F}
open Phys.Reader Phys.Reader.Collect Phys.Bands.Level Packing Recovery NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Cabinet F} {r₁ η c₁ : ℕ} {stack : IndexStack F}
  {addr : Addr} {board₀ : Flip.Board F} {C₁ : Matrix (Fin n) (Fin n) F}
  {D₁ H₁ : ℕ} {s₀ : Fin n → ℤ} {R₁ : Region} {ν : V → R₁.H} {d₀ : V → ℕ}
  {e₁ : Fin y₁.width ↪ Fin n} {X : Upper (Fin y₁.width)}
  {φ₁ : Fin y₁.width → Fin y₁.width} {q₁ : Fin y₁.width → ℤ}
  {σ₁ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y₁.width}
  {P₂ : FamilyOut F (Fin y₁.width)}
  {G₁ : Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
  {C₂ : Form F (Fin y₁.width → F)} {δ : ℝ} {solver : Code F (Blocks.Task F) IDs}
open Circuit Elim NR53.Substitute
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}
variable {changes : Selection m} {Z₁ : List (Fin y₁.width)} {old bits : Mem Bool}

def carton (x₀ : Cabinet F) (tbl : Tables) (board₀ : Flip.Board F)
    (d₂ : Desk F) (y₁ : Reentry F) (out : Returned F) : Ledger.Masks.Carton F :=
  (((x₀,tbl,board₀),d₂.blank),y₁,out.2)

theorem Closing.erased
    (h : Closing d₂ e₁ B D k t₁ C₂) :
    Closing d₂.blank e₁ B D k t₁ C₂ :=
  ⟨h.stored,h.valid,h.routed,h.color,h.reach,h.board,h.owned,h.applies⟩

theorem old_price (t : x₀.1.1.1.1.1 = (n,r₁))
    (h : ∀ i : Fin n, Pile.Sums i.val (x₀.2 i.val)) :
    ∀ i : Fin n, Branched.Window.leaf (Repair.Actual.Observed.depot (Uncut.thin x₀)) i.val =
      leafPrice n x₀ i := by
  let z := Repair.Actual.Observed.depot x₀
  have v : Branched.Window.axes z = n := congrArg Prod.fst t
  have f : Rounds.Summed z := fun i a => h ⟨i,a.trans_eq v⟩
  have r := Branched.Window.leaf_exact f
  rw [v] at r
  exact r

theorem zero_cut (v : Alt C₁) (a : Fin y₁.width ↪ Fin n) :
    ∃ H : Form F (Fin y₁.width → F), Spin.physical H = C₁.submatrix a a := by
  refine ⟨(matrixForm v).pull (Crop.incl F a),?_⟩
  have u := Branched.physical_eq v
  ext i j
  exact (Crop.at_entry a (matrixForm v) i j).trans (congrFun (congrFun u _ ) _)

theorem Atlas.cut (o : Atlas F V n d m) : CutList o.order :=
  ⟨o.nodup,fun g => by simpa using (show g ∈ o.order.toFinset by rw [o.total];simp)⟩

/-! Direct critical-path coverage and truncation of the ledger rollback. -/
section
open NR53.Wedge.Spin.Deferred.Ledger.Masks
variable {j₁ : V → Fin y₁.width} {δ₀ : V → Act F y₁.width}
    {Γ : V → Spin.Structure (Fin y₁.width)}
    {U₀ : V → Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
    {J₁ : Selection m} {base : V → ℕ} {ξ : Fin n → ℤ}
    {Δ : Set (Fin y₁.width)} {b₁ : Carton F}

theorem Recipe.covered
    (a : Recipe o.base x₀ C₁ (Recording.label o.task) s₀ r₁ m D₁ H₁ stack d₀
      (Branched.ticket o.task) R₁ ν o.labels) :
    ∀ i ∈ Hidden.area n (tables n r₁ D₁ H₁ x₀), ∃ g, i ∈ o.base.area g := by
  intro i h
  obtain ⟨d,c,u⟩ := Hidden.tag a.verified a.rows h
  obtain ⟨g,e⟩ := a.anchors.cover _ _ c
  have l := (a.verified.member_data c.1 u r₁ H₁).2.1
  exact ⟨g,(a.owner _ _).mp (l.trans (congrArg Fin.val e.symm))⟩

theorem lifted_path [NeZero n]
    (a : Recipe o.base x₀ C₁ (Recording.label o.task) s₀ r₁ m D₁ H₁ stack d₀
      (Branched.ticket o.task) R₁ ν o.labels)
    (w : Witness o.base x₀ C₁ (Recording.label o.task) d₀ o.shape o.lower)
    (z : Hidden.Matched x₀ (Recording.label o.task) s₀)
    (f : Hidden.Ticket n r₁ η N x₀ (tables n r₁ D₁ H₁ x₀) board₀)
    (h : Closing d₂ e₁ o.base D k t₁ C₂) :
    let b₁ := carton x₀ (tables n r₁ D₁ H₁ x₀) board₀ d₂ y₁ out
    Rolled b₁.roll e₁ o.base o.lower D o.order := by
  intro b₁ b g i p u y
  have q := a.verified
  rw [a.color] at q z
  have e : b₁.width = n := congrArg Prod.fst f.length
  have t : b₁.height = r₁ := congrArg Prod.snd f.length
  unfold Carton.roll
  rw [e,t]
  exact Pull.formula h.erased o.cut o.data q a.rows a.anchors w z f p y

/-! Register the actual upper tape and real archived lower branches on exactly the requested clocks. -/
section
variable {M₁ : Form F (Fin y₁.width → F)}
  {Q₀ : Fin y₁.width → ℤ} {χ₁ : Fin n → Bool} {g₁ : V}
open NR53.Wedge.Spin.Deferred.Ledger.Pack

set_option maxHeartbeats 1150000 in
theorem lodge
    (recp : Recipe o.base x₀ C₁ (Recording.label o.task) s₀ r₁ m D₁ H₁ stack d₀
      (Branched.ticket o.task) R₁ ν o.labels)
    (p : x₀.1.1.1.1.1 = (n,r₁))
    (prices : o.costs = leafPrice n x₀)
    (sums : ∀ i : Fin n, Pile.Sums i.val (x₀.2 i.val))
    (sh : Shelved e₁ o.base D o.labels (Branched.ticket o.task) o.costs o.shape o.lower
      j₁ δ₀ Γ U₀)
    (ss : Synced e₁ o.base D X φ₁ (leafFees y₁.width y₁.source.table) (tones y₁.width y₁.source.rows))
    (loc : InPort y₁.source σ₁ y₁.addr φ₁ y₁.hidden y₁.ranges X)
    (face : Bound.Face y₁.source φ₁ X (Spin.physical (forestForm C₂ G₁)) q₁ P₂ G₁)
    (wide : Reduce.Peel.Wide y₁.width y₁.source.tape)
    (rows : KeepsRows y₁.width y₁.source.rows y₁.source.tape y₁.ranges.1)
    (mask : ∀ i : Fin y₁.width, out.2.1 i.val = true ↔ i ∈ Δ)
    (cl : Closing (atEnd r₁ m x₀ stack (tables n r₁ D₁ H₁ x₀) v y₁) e₁ o.base D k
      t₁ (forestForm C₂ G₁)) :
    let a := tables n r₁ D₁ H₁ x₀
    let b := carton x₀ a board₀ (atEnd r₁ m x₀ stack a v y₁) y₁ out
    Shelves o.base C₁ (Recording.label o.task) o.costs (Branched.ticket o.task) o.labels
        o.shape o.lower (orderTag n b.tape) base →
    (∀ g, Collect.Limits (orderTag n b.tape) (base g) (base g+(o.shape g).nodes) (o.base.area g)) →
    SoundRows (Hidden.area n a) b.tape →
    Bands.Compact n (lights n r₁) b.tape →
    Amend b.notice b.orders y₁.source.rows r₁ e₁ o.base j₁ o.shape base
      y₁.source.tape b.tape Δ X D φ₁ (leafFees y₁.width y₁.source.table)
      (forestForm C₂ G₁) k t₁ o.costs := by
  intro a b cards limits sound compact
  have st := cl.stored
  have src := Carton.manifest (b₂:=b) cards limits sound recp.owner recp.covered st sh.entry
  have col : Columns.Carries (orderTag y₁.width y₁.source.tape) 0 X :=
    ⟨_,_,_,_,_,_,_,face.tape.kept⟩
  have high := upper_bands (b₂:=b) rfl src loc.count loc.fresh loc.rows rows
    (face.has_row loc.count wide) col
  have w : b.width = n := congrArg Prod.fst p
  have sz : b.height = r₁ := congrArg Prod.snd p
  have low : Strata b.low n r₁ := by
    rw [← sz]
    exact lower_bands (b₂:=b) (e:=e₁) rfl w (sz.trans_le recp.rows)
      (by rw [sz];exact compact) st.link.label mask
  have h := Carton.bound (b₂:=b) rfl src high low st.link.label mask wide sound
    (depth_of_cards cards) sh.reach recp.anchors.side
  have maps := Carton.unified (b₂:=b) h src cards ss sh.entry col loc.count
  exact Carton.amended (b₂:=b) maps cl.erased mask
    (fun i => (old_price p sums i).trans (congrFun prices.symm i)) loc.marks (fun _ _ => rfl)

/-! The registration records the board and both validated batches before any postorder update. -/
section
variable {τ₂ : Fin y₁.width → ℤ}
  {M₂ : Form F (Fin y₁.width → F)}
  {β₁ : Spin.Structure (Fin y₁.width)}
  {sample : Ext F (Fin y₁.width → F)}
  {l₂ : Ordinary.Answer}

def AtRegister (b : Carton F) (o : Atlas F V n d m) (r₁ k : ℕ) (y₁ : Reentry F)
    (e : Fin y₁.width ↪ Fin n) (D : V → Act F n) (X : Upper (Fin y₁.width))
    (φ₁ : Fin y₁.width → Fin y₁.width) (j₁ : V → Fin y₁.width)
    (Δ : Set (Fin y₁.width)) (Z₁ : List (Fin y₁.width))
    (H : Form F (Fin y₁.width → F)) :=
  ∃ C base H₀ rows entries,
    Registered b.notice b.orders y₁.source.rows r₁ e o.base j₁ o.shape base
      y₁.source.tape b.tape Δ X D φ₁ (leafFees y₁.width y₁.source.table) H k
      (rowBits y₁.width y₁.source.rows) o.costs o.lower o.order Z₁ H₀ b.main b.ordinary rows entries ∧
    Shelves o.base C (Recording.label o.task) o.costs (Branched.ticket o.task) o.labels
      o.shape o.lower (orderTag n b.tape) base ∧
    Spin.physical H₀ = C.submatrix e e ∧
    Bands.Compact n (lights n r₁) b.tape

/-! Read a backed suspended forest and issue both batches without any unlisted oracle. -/
set_option maxHeartbeats 1900000 in
theorem Backing.register [NeZero n]
    (b₀ : Backing o x₀ board₀ addr stack r₁ D₁ H₁ η N)
    (prices : o.costs = leafPrice n x₀)
    (sums : ∀ i : Fin n, Pile.Sums i.val (x₀.2 i.val))
    (st : Stored v e₁ o.base D k)
    (snd : o.Sound K costs L J σ₁ e₁ D X φ₁ φ₁ (leafFees y₁.width y₁.source.table)
      q₁ (tones y₁.width y₁.source.rows) P₂ G₁ C₂)
    (loc : InPort y₁.source σ₁ y₁.addr φ₁ y₁.hidden y₁.ranges X)
    (face : Bound.Face y₁.source φ₁ X (Spin.physical (forestForm C₂ G₁)) q₁ P₂ G₁)
    (enc : Flip.Encodes y₁.source.table.1 (Spin.physical (forestForm C₂ G₁))
      (rowBits y₁.width y₁.source.rows))
    (wide : Reduce.Peel.Wide y₁.width y₁.source.tape)
    (rows : KeepsRows y₁.width y₁.source.rows y₁.source.tape y₁.ranges.1)
    (sh : Shelved e₁ o.base D o.labels (Branched.ticket o.task) o.costs o.shape o.lower
      j₁ δ₀ Γ U₀)
    (mask : ∀ i : Fin y₁.width, out.2.1 i.val = true ↔ i ∈ Δ)
    (z : ∀ i, i ∈ Z₁ ↔ i ∈ Δ)
    (flip : Flipped out.2.2 e₁ o.base D d₂ o.order Z₁
      (contactForm o.base.sockets o.base o.lower D o.order (Pad e₁ (forestForm C₂ G₁))) M₁ Q₀) :
    let a := tables n r₁ D₁ H₁ x₀
    let b := carton x₀ a board₀ (atEnd r₁ m x₀ stack a v y₁) y₁ out
    AtRegister b o r₁ k y₁ e₁ D X φ₁ j₁ Δ Z₁ (forestForm C₂ G₁) := by
  intro a b
  have h := b₀.closing st snd loc enc
  obtain ⟨C₁,s₀,R₁,ν,d₀,recp,w,tagged,z₁,old⟩ := b₀.saved
  obtain ⟨base,cards,lim⟩ := tagged
  rw [← prices] at cards
  have p := b₀.hidden.length
  obtain ⟨sound,dn,compact,uses⟩ := sound_history recp.verified b₀.broad recp.rows p
    (recp.color.trans recp.anchors.side) D₁ H₁ sums
  have up : Checked y₁.width y₁.source.tape := by
    intro i u
    change i < y₁.source.count at u
    exact checked_upper face.tape.kept (Nat.zero_le i)
      (by rw [zero_add,←loc.count];exact u)
  obtain ⟨H₀,r⟩ := zero_cut (y₁:=y₁) old.alt e₁
  have v₁ := lodge (board₀:=board₀) recp p prices sums sh snd.synced loc face
    wide rows mask h cards lim sound compact
  have a₁ : Rolled b.roll e₁ o.base o.lower D o.order :=
    lifted_path (out:=out) recp w z₁ b₀.hidden h
  have t : b.width = n := congrArg Prod.fst p
  obtain ⟨x,y,ready⟩ := Carton.certificate (b₂:=b) v₁ t up dn loc.fresh uses
    flip old r a₁ o.cut z
  exact ⟨C₁,base,H₀,x,y,ready,cards,r,compact⟩

end

end

end

end NR53.Wedge.Spin.Deferred.Ledger
