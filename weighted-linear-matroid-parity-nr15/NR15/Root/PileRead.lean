import NR15.Root.PileSecond

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pile
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display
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

variable {d : Deck} {Q : Finset I} {a₁ : I}

def leaves (B : Gate.Board) (s : Stack) : Stack :=
  (s.1,tab 0 s.1 (fun i => Gate.outgoing B (s.2 i)))

def bits (B : Gate.Board) (Y : Cards F) (s : Stack) (a : Stack) :=
  if kind Y (s.2 0) = 1 then blockAt Y (s.2 0)
  else Stack.push a (Gate.incoming B (s.2 0))

def read (B : Gate.Board) (Y : Cards F) (s : Stack) := bits B Y s (leaves B s)

theorem quick_read :
    Quick F (fun x : Gate.Board × Cards F × Stack => x.2.2.1)
      (fun x => read x.1 x.2.1 x.2.2) := by
  let X := Gate.Board × Cards F × Stack
  have d : Quick F (fun x : X => x.2.2.1) (fun x => leaves x.1 x.2.2) :=
    Quick.pair (Quick.fixed _ (by circuit)) (Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : X × ℕ => Gate.outgoing x.1.1 (x.1.2.2.2 x.2)) by circuit))
  exact d.step (g:=fun x : X × Stack => bits x.1.1 x.1.2.1 x.1.2.2 x.2)
    (Quick.fixed _ (by circuit))


variable (w : Packed K h ρ S U W R V H e ι χ m r z B Y t b d)
include w

variable (u : Hall.Last K h ρ S U R V H e i)
include u
local notation "top" => Role.area (e i)
local notation "r₁" => Hall.below e (top) R
local notation "v₁" => Hall.below e (top) V
local notation "h₁" => Hall.below e (top) H
local notation "old" => retire B (last d) t

variable (z₁ : e ((last d).2 0) = .second Q x y)
include z₁

theorem Packed.read_second (n : Set.InjOn ι W) :
    Vault.Pointed ι Q (Stack.push (leaves B (last d)) (Gate.incoming B ((last d).2 0))) := by
  have g : Set.InjOn (out e) (support (last d)) := by
    intro j p k q h
    obtain ⟨x,y⟩ := (w.second_mem u z₁).mp p
    obtain ⟨r,s⟩ := (w.second_mem u z₁).mp q
    exact u.bound.unique _ (mem_inter.mp x).1 _ (mem_inter.mp r).1 _ _ _ y (by rw [h];exact s)
  have y : Set.InjOn ι Q := n.mono (by
    rw [w.region u z₁]
    exact show (↑(top) : Set I) ⊆ W from u.inside.trans (subset_union_left.trans w.ready))
  have h₀ := (w.shot.label.second _ (mem_inter.mp (w.front u).1).2 _ _ _ z₁).1
  rw [h₀]
  have l : Stack.Names ι (leaves B (last d)) (Q.erase x) := by
    rw [Stack.Names,←w.arms u z₁,support,image_image,image_image]
    apply image_congr
    intro j b
    have c : j < (last d).1 := mem_range.mp b
    rw [leaves];dsimp only
    rw [tab_in _ _ c]
    exact w.outgoing u z₁ (mem_image_of_mem _ b)
  refine ⟨y,?_,?_⟩
  · simpa only [Stack.Names,support,insert_erase (w.single u z₁).mem] using l.push x
  have t : (last d).1 = (support (last d)).card := by
    rw [(w.sorted u).list.1];exact (w.sorted u).list.2
  change (last d).1+1 = _
  rw [t,←card_image_iff.mpr g,w.arms u z₁,card_image_iff.mpr y]
  exact card_erase_add_one (w.single u z₁).mem


omit z₁ in
theorem Packed.pointed (n : Set.InjOn ι W) :
    Vault.Pointed ι (top) (read B Y (last d)) := by
  rw [read,bits]
  have a := (w.front u).1
  have y := (mem_inter.mp a).2
  have f := w.shot.label.flag y
  split
  next t =>
    rw [← (w.front u).2]
    exact w.shot.label.first _ y (f.mp t)
  next t =>
    obtain ⟨_,_,_,p⟩ := Valid_second (u.valid _ (mem_inter.mp a).1) (mt f.mpr t)
    rw [←w.region u p]
    exact w.read_second u p n

omit z₁ in
theorem Packed.fits : Fits K h (S \ (top)) U W (v₁) e (top) := by
  have t := sdiff_union_of_subset u.inside
  exact ⟨by rw [t];exact u.yard,by rw [t];exact u.apart,disjoint_left.mpr (fun _ p q => (mem_sdiff.mp p).2 q),
    u.inside.trans (subset_union_left.trans w.ready),fun _ p _ q => u.silent p q⟩

end NR15.Root.Pile
