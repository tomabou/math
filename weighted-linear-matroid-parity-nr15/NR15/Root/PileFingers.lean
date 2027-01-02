import NR15.Root.PileRead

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

variable {s : Stack} {values : Mem ℕ} {paint : Mem Bool}

theorem denote (u : Vault.Pointed ι S s) :
    ∃ l : List I, Seat.Refers ι s l ∧ ∀ i, i ∈ l ↔ i ∈ S := by
  choose f m d using (fun i : Fin s.1 => mem_image.mp (u.2.get i.isLt))
  refine ⟨List.ofFn f,⟨(List.length_ofFn).symm,fun j h => ?_⟩,fun i => ?_⟩
  · rw [List.getElem_ofFn]
    exact (d ⟨j,by simpa using h⟩).symm
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact m j
  intro v
  obtain ⟨j,y,q⟩ := u.2.exists (mem_image_of_mem ι v)
  exact ⟨⟨j,y⟩,u.1 (m _) v ((d _).trans q)⟩

theorem without (u : Vault.Pointed ι S s) (p : x ∈ S) :
    Vault.Pointed ι (S.erase x) (Seat.omitSelf s (ι x)) := by
  have z := Chain.take_lists u.2 (fun i => !decide (i = ι x))
  have a : (S.erase x).image ι = (S.image ι).filter (fun i => !decide (i = ι x)) := by
    ext j
    simp [mem_image]
    constructor
    · rintro ⟨i,⟨a,b⟩,rfl⟩
      exact ⟨⟨i,b,rfl⟩,fun z => a (u.1 b p z)⟩
    rintro ⟨⟨i,a,rfl⟩,b⟩
    exact ⟨i,⟨fun z => b (by rw [z]),a⟩,rfl⟩
  refine ⟨u.1.mono (fun _ q => (mem_erase.mp q).2),?_⟩
  rw [a]; exact z

theorem fingers (u : Vault.Pointed ι S s) (d : UnitStar h x S)
    (rank : ∀ y ∈ S, values (ι y) = ρ y) (b : Ranked h ρ) :
    ∃ D : List I, Seat.Refers ι (Seat.fingers s values (ι x)) D ∧ Arms h ρ S x D ∧
      D.length+1 = S.card := by
  let q := Seat.omitSelf s (ι x)
  have y := without u d.mem
  have t : Stack.Lists (Seat.byRank q values) ((S.erase x).image ι) :=
    Seat.upon (s:=(q,Seat.keys q values)) y.2
  obtain ⟨D,r,v⟩ := denote ⟨y.1,t⟩
  refine ⟨D,r,⟨d,fun i => (v i).trans (by simp [and_comm]),?_,b⟩,?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j m n p
    have a := Seat.down q values (n.trans_eq r.1.symm) p.le
    have l (k : ℕ) (p : k < D.length) := (mem_erase.mp ((v _).mp (List.getElem_mem p))).2
    rw [r.2 i m,r.2 j n,rank _ (l i m),rank _ (l j n)] at a
    refine ⟨a,fun z => p.ne (t.inj (mem_range.mpr (m.trans_eq r.1.symm))
      (mem_range.mpr (n.trans_eq r.1.symm)) ?_)⟩
    rw [r.2 _ m,r.2 _ n,z]
  rw [←r.1,t.2,card_image_iff.mpr y.1]
  exact card_erase_add_one d.mem

end NR15.Root.Pile
