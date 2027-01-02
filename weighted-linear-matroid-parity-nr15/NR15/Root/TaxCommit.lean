import NR15.Root.TaxEnd
import NR15.Root.TaxDeposit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Tax
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

variable (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (st : Stage M W U V₀ o a c rank γ id v N Q₀ R g G H₁ L₀ ε H₀ s₀ h u₄ u cache
      p₃ q₃ thin sum bill W₀)

variable {t₀ : ℕ} {P₀ : Finset ℕ}
    (sound : TF.Sound F J₁)
    (fund : 4*black v ≤ Q₀)

variable (pe : Pending M W U o a rank γ id v N Q₀ R g G H₁ δ s₀ h u₄ u u₁ cache cache'
    p₃ q₃ p₀ q₀ W₀ J₁ P₀ j₀ rep m n t₀)
include basis settings st pe

omit basis settings st pe
def main (kit : Kit) (v : View F) (s : Phase.Pair F) (R g : ℕ)
    (z x : Place (Axis I Y) F) (ca : Cache F) (p q : ℕ) (rep : Gate.Horizon.Report F) :
    Gallery.Main F := ((((v,x.c),x.d,rep),s,R,g),
      Haul.posed kit (Cargo.panel z.c) (chamber v s) ca x.c x.d p q)

variable (w : Gallery.Accepted M W U o a rank γ id v s₀ h N (Band.kit N Q₀ G H₁)
      u u₂ u₁ p₁ q₁ p₀ q₀ Q i x P H rep k₀ m)
    (d : Delivered (remaining M o a U) rank o a u₂.S (W \ U) u₂.V u₂.e i x P b Z)

include basis settings st pe nc sound fund w d
open Haul (cost)
set_option maxHeartbeats 1500000 in
theorem Stage.commit (r : P₀ = Pipe.plus u₂.g P) (j : j₀ = k₀+1) (y : s₀.1.1.1 < g) :
    let kit := Band.kit N Q₀ G H₁
    let levels := bank N Q₀ R g G H₁ ε
    let invoice := price N Q₀ R g G H₁ (capacity v) ε
    let unit := main kit v s₀ R g u₄ u₁ cache' (p₃+p₀) (q₃+q₀) rep
    ∃ (s₁ : Phase.Pair F) (u₅ u₆ : Place (Axis I Y) F), ∃ new p₄ q₄ W₁ h' c₁ U₁ thin₁ L T,
      Stage M W (U ∪ Z) U₁ o b c₁ rank γ id v N Q₀ R g G H₁ L₀ ε H₀ s₁ h'
        u₅ u₆ new p₄ q₄ thin₁ (sum+(changes a b).card) (bill+L) W₁ ∧
      s₁.1.1.1 = s₀.1.1.1+1 ∧ W₀ ≤ W₁ ∧ P₀.card ≤ 4*((changes a b).card+1) ∧
      cost kit (p₃+p₀) (q₃+q₀) + cost kit p₄ q₄ + deposit kit h' (color γ) u₆ p₄ q₄ ≤
        1 + deposit kit h (color γ) u p₃ q₃ ∧
      (Gallery.next δ 5 J₁).Runs unit (Tax.value s₁ u₅ u₆ new p₄ q₄) (factor N L₀ * L + T) ∧
      ∀ W', W₁ ≤ W' → Peak R g W' →
      (T:ℝ) + Haul.balance kit (levels W') (chamber v s₁) u₅.c new ≤
        escrow kit (levels W') cache' m + invoice W' (p₃+p₀) (q₃+q₀) P₀.card +
        invoice W' p₄ q₄ 0 := by
  intro kit levels invoice unit
  subst P₀ j₀
  let t := Turn.ticket R g v s₀ (Gallery.assign ((v,u₁.c),u₁.d,rep))
  let s₁ := (Turn.receipt t).1.2.2
  let W₁ := Fare.grow R g W₀ (Port.width s₁.1.2)
  have gg : W₀ ≤ W₁ := Fare.grew
  obtain ⟨ap,U₁,c₁,pr⟩ := Gallery.step w d settings st.progress st.seed y
  have a : Volume R g o b s₁ W₁ := st.volume.grow st.progress basis pr d.rise
  have c := basis.setup a.peak
  have post : rate Q₀ R g W₁ s₁.1.2 := basis.fits a.peak a.inside
  have entry := Gallery.opened (u₂:=u₂) settings pr ap
    (Fare.covers c basis.extra post (basis.cover a.peak))
  have b₁ := st.room.motion pe.path.motion
  have b₂ := st.room.motion w.head.motion
  have payable : 4*black v ≤ (levels W₁).K := by
    unfold levels bank
    rw [Fare.cap]
    exact fund
  obtain ⟨z,z',new,T,D,tim,ax,cl,ae,af,bx,sc,pay,lo,ma,ready,rfl,t₀,cap⟩ :=
    Gallery.execute w d nc settings st.progress st.seed b₁.mass b₂.mass b₂.paid b₂.ink
      entry sound (st.drive basis settings gg a.peak) (Fare.vary pe.running)
      pe.reply payable pr (retag basis a.peak post)
  rw [add_assoc] at tim
  refine ⟨s₁,z,z',new,_,_,W₁,_,c₁,U₁,_,Turn.full N ε t,_,
    ⟨pr,a,ap,sc,ax,cl,bx,pay.fresh,pay.flow,b₂.tend pay ae af ma lo,ready⟩,
    rfl,gg,Gallery.actual w d st.progress.cur,pay_win _ _ w.head.motion w.paid pay,tim,?_⟩
  intro W' l a'
  have r : P.card ≤ N := (Gallery.logical w d st.progress.cur).trans <|
    (Gallery.logical_small w d st.progress.cur).trans <| le_trans (by omega) (fund.trans basis.fit)
  exact Fare.change (m:=capacity v) (D:=consume v s₀ u₁.c) (D':=consume v s₁ z.c)
    (P:=Pipe.plus u₂.g P) (p:=p₃+p₀) (q:=q₃+q₀)
    c (basis.setup a') (basis.mono a.peak l)
    (st.fits basis gg a.peak) post settings.room r t₀ cap


end NR15.Root.Board.Tax
