import NR15.Root.CargoRates

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F}
variable (c : Capped ε X r v χ S)
include c
local notation "fee" => bid (Prod.snd (Prod.fst v)) X χ S
local notation "Z" => TF.scale (Prod.snd (Prod.fst v))

variable (w : Office K h ρ ι χ W S v) (u : S ⊆ W)
    (a : Yard K h S) (point : Vault.Pointed ι S s)
include w u a point
local notation "seed" => Vault.seed (Prod.fst (Prod.fst (Prod.fst v))) s
  (Prod.fst (Prod.snd v)) (Prod.fst (Prod.snd (Prod.snd v)))
local notation "arg" => (((Prod.fst (Prod.fst (Prod.fst v))),s),
  Prod.fst (Prod.snd v),Prod.fst (Prod.snd (Prod.snd v)))

omit c a point u in
theorem Office.thin (z : Q ⊆ S) : Office K h ρ ι χ W Q v :=
  ⟨w.visible,w.grade,w.bij,w.color,fun _ p => w.names _ (z p),
    fun _ p => w.rank _ (z p),w.room,w.large⟩

omit c in
theorem Office.prep : Fieldwork.Prepared K h S ι χ (seed) :=
  w.visible.prepared point u a w.names (fun _ p => w.color _ (u p)) w.grade

omit a in
theorem Office.priced (δ : 0 < ε) :
    (Vault.prepare F δ).Runs (arg) (seed) (fee) :=
  Vault.prepare_runs δ point (fun _ p => w.color _ (u p)) c.sampling

theorem Office.lower (v₀ : UnitStar h x S) (rank : Ranked h ρ)
    :
    ∃ l, ArmLine h ρ S x l ι χ v.1.2 (Seat.fingers s v.2.2.2 (ι x)) v.2.1 ∧
      (Seat.fingers s v.2.2.2 (ι x)).1+1 = S.card := by
  obtain ⟨l,d,y,t⟩ := Pile.fingers point v₀ w.rank rank
  exact ⟨l,⟨y,arm_length a y,d,fun _ g => w.color _ (u g),point.1,c.machine⟩,
    by rw [d.1,t]⟩

theorem Office.upper (r₀ : TF.Sound F J) (rank : Ranked h ρ)
    (d₀ : Section.Cert K h (.first S x f))
    (ink : Flag.M1.Tint χ (fun _ => 0) (.first S x f))
    (co : ∀ i ∈ S, control (ι i) = f i) :
    ∃ y L, J.Runs (simple (seed) control v.2.2.2 v.1.2) y (fee) ∧
      FirstLine K h ρ S x (trim S f) L ι χ v.1.2 s y.1 v.2.2.1 control ∧
      Carrier.Sized χ S y.1.1 (Z) := by
  have d : Section.Cert K h (.first S x (trim S f)) := crop_cert d₀
  have k : Hubs.MonoRow χ (χ x) (trim S (trim S f)) := by
    intro i p
    have q : i ∈ S := by_contra fun g => p (trim_on S _ i g)
    rw [trim_in q] at p
    exact crop_mono ink i p
  have h₀ : ∀ i ∈ S, control (ι i) = trim S f i :=
    fun i p => (co _ p).trans (trim_in p _).symm
  have h₁ := w.prep u a point
  obtain ⟨y,L,g,r,rep,norm⟩ := h₁.serve r₀ k h₀ w.rank
    (fun _ p => w.room _ (u p)) rank d.2.2 d.2.1 c.large.le
  obtain ⟨b,t,s₀⟩ := Carrier.reply h₁ rep
  exact ⟨y,_,J.mono r c.tf,⟨d,norm,trim_on _ _,a.idem,Pile.nonempty a d norm,t,point,
    s₀,Seat.independent_lift rep.accepted.independent,w.names,h₀,c.large,Pile.crop_mono ink⟩,b⟩

end NR15.Root.Cargo
