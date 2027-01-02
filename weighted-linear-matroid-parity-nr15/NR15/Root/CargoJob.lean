import NR15.Root.CargoOffice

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

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

def draft (v : Desk F) (s : Stack) : Vault.Local F :=
  ((v.1.1.1,s),v.2.1,v.2.2.1)

def split (F : Type) [Field F] [DecidableEq F] (δ : 0 < ε) :
    Job F (Desk F × Stack) (Flag.Inventory F) :=
  (Job.step (fun x => draft x.1 x.2) (by circuit)).seq <|
    (Vault.prepare F δ).seq (Partition.solve F)

def weave (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Desk F × Flag.Label F) (Wires.Flagged F) :=
  ((Vault.prepare F δ).along (fun x => draft x.1 x.2.1) (by circuit)).seq <|
    (Job.step (fun x => simple x.2 x.1.2.2.2.2 x.1.1.2.2.2 x.1.1.1.2) (by circuit)).seq <|
    J.seq (Job.step Prod.fst (by circuit))

def order (F : Type) [Field F] [DecidableEq F] :
    Job F (Desk F × Stack × ℕ) Stack :=
  (Job.step (fun x => (x.2.1,x.1.2.2.2,x.2.2)) (by circuit)).seq
    (Job.fast _ _ Seat.quick_index)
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


theorem Office.split (δ : 0 < ε) :
    ∃ A L, (Cargo.split F δ).Runs (v,s) A (fee) ∧
      OrderedParts K h (S.card/2) S L ∅ ∧ Print ι L A ∧
      Flag.M1.Toned χ (fun _ => 0) L := by
  obtain ⟨A,L,r,t⟩ := (w.prep u a point).work
  exact ⟨A,L,⟨draft v s,⟨rfl,c.plus⟩,(seed),w.priced c u point δ,
    (Partition.solve F).mono r c.partition⟩,t⟩

theorem Office.weave (δ : 0 < ε) (r₀ : TF.Sound F J) (rank : Ranked h ρ)
    (d₀ : Section.Cert K h (.first S x f))
    (ink : Flag.M1.Tint χ (fun _ => 0) (.first S x f))
    (co : ∀ i ∈ S, control (ι i) = f i) :
    ∃ y L, (Cargo.weave δ J).Runs (v,(s,true,ι x,control)) y (fee) ∧
      FirstLine K h ρ S x (trim S f) L ι χ v.1.2 s y v.2.2.1 control ∧
      Carrier.Sized χ S y.1 (Z) := by
  obtain ⟨y,L,r,t⟩ := w.upper c u a point r₀ rank d₀ ink co
  refine ⟨y.1,L,?_,t⟩
  exact ⟨((v,s,true,ι x,control),(seed)),⟨rfl,w.priced c u point δ⟩,
    simple (seed) control v.2.2.2 v.1.2,⟨rfl,c.plus⟩,y,r,⟨rfl,c.plus⟩⟩

theorem Office.order (rank : Ranked h ρ) (d₀ : UnitStar h x S) :
    ∃ t l, (Cargo.order F).Runs (v,s,ι x) t (fee) ∧
      ArmLine h ρ S x l ι χ v.1.2 t v.2.1 ∧ t.1+1 = S.card := by
  obtain ⟨l,u'⟩ := w.lower c u a point d₀ rank
  exact ⟨_,l,⟨(s,v.2.2.2,ι x),⟨rfl,c.plus⟩,⟨rfl,c.sort point.size⟩⟩,u'⟩

end NR15.Root.Cargo
