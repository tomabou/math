import NR15.Root.DisplayFirst

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {s q : Stack} {paint : Mem Bool} {D₁ : List I}

variable {wire : Wires.Flagged F} {owner : Mem ℕ} {control : Mem F} {P₀ : Port.Factors F}
open NR15.Flag.Ordered.TF (emitted)

structure FirstLine (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S : Finset I)
    (x : I) (f : I → F) (L : Flag.Sequence I F) (ι : I → ℕ) (χ : I → Bool) (m : ℕ)
    (s : Stack) (wire : Wires.Flagged F) (owner : Mem ℕ) (control : Mem F) : Prop where
  cert : Section.Cert K h (.first S x f)
  norm : Normal K h S f ρ L
  on : On S f
  idem : ∀ i, h (h i) = h i
  live : 0 < L.length
  feeds : Feeds ι χ S L wire.1
  list : Vault.Pointed ι S s
  reach : Wires.Reach ι h L wire
  indep : LinearIndependent F (emitted L)
  ownerAt : ∀ i ∈ S, owner (ι i) = ι (h i)
  controlAt : ∀ i ∈ S, control (ι i) = f i
  room : S.card < m
  mono : Wires.Mono χ (χ x) f
variable (w : FirstLine K h ρ S x f L ι χ m s wire owner control)
include w
local notation "cur" => Gate.extent B
local notation "len" => Wires.len (Prod.fst wire)
local notation "I₀" => zone B (len)
local notation "count" => width (len) (χ x)
local notation "lane" => zone B (count)
local notation "newE" => stamp e S x f L (cur)
local notation "newR" => retag r (proxy (cur) (len) (χ x)) (cur)
local notation "pins" => firstPlace (cur) t b m (ι x) (χ x) wire
local notation "marks" => firstCard (cur) s (χ x) wire owner control
local notation "newB" => grow B (count) (pins)
local notation "newY" => write Y (cur) (count) (marks)

theorem FirstLine.actual (i : ℕ) (d : i < L.length) :
    Live h S L[i].2 := by
  have a := w.indep
  have u : L = L.take i ++ L[i] :: L.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons d,List.take_append_drop]
  rw [u] at a
  obtain ⟨g,t,y⟩ := Loom.attest a
  exact (Won.hit (w.norm.found _ _ _ u g t y)).1

theorem FirstLine.patch (d : i < L.length) :
    Ledger.Patch ι L[i].2 f (Wires.arms wire i,owner,control) (m-1) := by
  have p := w.actual i d
  have t := w.reach.support i d
  refine Ledger.first p.2.1 (fun _ _ => w.idem _) t ?_
    (fun _ u => w.ownerAt _ (p.1 u)) (fun _ u => w.controlAt _ (p.1 u))
  rw [t.2]
  exact card_image_le.trans ((card_le_card ((filter_subset ..).trans p.1)).trans
    (Nat.le_sub_one_of_lt w.room))

theorem FirstLine.pack : Pack K h ρ (.first S x f) (I₀) (newE) := by
  rw [zone,w.feeds.size]
  exact first_pack w.cert w.norm w.on w.live

end NR15.Root.Display
