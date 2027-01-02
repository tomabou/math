import NR15.Root.DisplayThin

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
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

theorem plus_eq (u : ∀ i ∈ R, g i = r i) : plus g R = plus r R := by
  rw [Pipe.plus,Pipe.plus,image_congr u]

variable (v : Panel ι χ m z e R V r B)
include v

theorem Panel.rename (u : ∀ i ∈ R, g i = r i) :
    Panel ι χ m z e R V g B := by
  have p : Places R V g := by
    refine ⟨v.sub,fun _ d => by rw [u _ d]; exact v.late _ d,?_,?_,?_⟩
    · intro i d; rw [u _ d]; exact v.free _ d
    · intro i d; rw [u _ d]; exact v.transit _ d
    intro i d j b; rw [u _ d,u _ b]; exact v.gap _ d _ b
  have y : Keys V R e g (Gate.family B) := by
    refine ⟨?_,?_,v.keys.group⟩
    · intro i d; rw [u _ d]; exact v.keys.fresh _ d
    intro i d j b; rw [u _ d,u _ b]; exact v.keys.hits _ d _ b
  refine ⟨p,(plus_eq u).subset.trans v.active,v.transitAt,
    fun _ d => by rw [u _ d]; exact v.out _ d,
    fun _ d => by rw [u _ d]; exact v.hue _ d,
    fun _ d => by rw [u _ d]; exact v.proxy _ d,v.input,
    fun _ d => by rw [u _ (v.sub d)]; exact v.echo _ d,y,?_,
    fun _ d _ b => by rw [u _ d]; exact v.before _ d _ b,
    fun _ d _ b => by rw [u _ d]; exact v.mask _ d _ b,
    fun _ d => by rw [u _ d]; exact v.feed _ d,
    fun _ d _ b x _ t => by rw [u _ t]; exact v.gateCopy _ d _ b x _ t⟩
  rw [plus_eq (R:=V) (fun i m => u i (v.sub m))]
  exact v.copies

variable {e' : ℕ → Role I F}


theorem Panel.cast (u : ∀ i ∈ R, e' i = e i) :
    Panel ι χ m z e' R V r B := by
  have y : Keys V R e' r (Gate.family B) := by
    refine ⟨?_,?_,?_⟩
    · intro i d; rw [u _ d]; exact v.keys.fresh _ d
    · intro i d j b; rw [u _ d,u _ b]; exact v.keys.hits _ d _ b
    intro i d j b; rw [u _ (mem_inter.mp d).2,u _ (mem_inter.mp b).2]; exact v.keys.group _ d _ b
  refine ⟨v.toPlaces,v.active,v.transitAt,
    fun _ d => by rw [Hall.out,u _ d]; exact v.out _ d,
    fun _ d => by rw [Hall.out,u _ d]; exact v.hue _ d,
    v.proxy,fun _ d => by rw [incoming,u _ (v.sub d)]; exact v.input _ d,
    v.echo,y,?_,
    fun _ d _ b => by rw [u _ d,u _ (v.sub b)]; exact v.before _ d _ b,
    fun _ d _ b => by rw [u _ d,u _ (v.sub b)]; exact v.mask _ d _ b,
    v.feed,fun _ d _ b => by rw [u _ (v.sub d),u _ (v.sub b)]; exact v.gateCopy _ d _ b⟩
  intro i p j q n f
  obtain ⟨a,b,c⟩ := v.copies i p j q n f
  rw [u i (v.sub a),u j (v.sub b)]
  exact ⟨a,b,c⟩

end NR15.Root.Display
