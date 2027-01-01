import FastLDMI.Window.Carry.Compression

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

open Queue
variable {flag : Bool} {il : List V} {a₀ p₀ : Slot V K} {slots : List (Slot V K)}

def make (v : Axis V) (flag : Bool) (m : V → V) (f : V → K) (h : V) :=
  let z := Spool.group v m h
  let r := Spool.fill v fun i =>
    ⟨if i ∈ z.value then (if m i = i then 0 else f i) else 0,
      steps [.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.write]⟩
  (⟨⟨h,z.value,r.value,flag⟩,z.cost+r.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩ : Result (Slot V K))

theorem make_ok (v : Axis V) (flag : Bool) (m : V → V) (f : V → K) (h : V) :
    (make v flag m f h).value = token flag m f h ∧
    (make v flag m f h).cost ≤ 35+v.len*28 := by
  obtain ⟨j,t⟩ := Spool.group_ok v (m:=m) (h:=h) (fun _ => family_mem)
  unfold make
  simp only [j]
  let p (i : V) := (⟨if i ∈ family m h then (if m i = i then 0 else f i) else 0,
      steps [.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.write]⟩ : Result K)
  obtain ⟨_,w⟩ := Spool.fill_ok v p (strip (family m h) (pending m f).rate) (n:=12)
    (fun _ => rfl) (fun _ => le_rfl)
  refine ⟨rfl,?_⟩
  change (Spool.group v m h).cost + (Spool.fill v p).cost + 20 ≤ _
  omega

def pack (v : Axis V) (flag : Bool) (m : V → V) (f : V → K) (rest : List (Slot V K)) :
    List V → Result (List (Slot V K))
  | [] => ⟨rest,steps [.read,.jump,.read]⟩
  | h::il =>
    let s := pack v flag m f rest il
    let a := make v flag m f h
    ⟨a.value :: s.value,s.cost+a.cost+steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩

theorem pack_ok (v : Axis V) (flag : Bool) (m : V → V) (f : V → K)
    (rest : List (Slot V K)) (il : List V) :
    let s := pack v flag m f rest il
    s.value = il.map (token flag m f) ++ rest ∧
      s.cost ≤ 3+(55+v.len*28)*il.length := by
  induction il with
  | nil => simp [pack,steps]
  | cons h il ih =>
    obtain ⟨a,b⟩ := ih
    obtain ⟨c,d⟩ := make_ok v flag m f h
    simp only [pack,a,c,List.map_cons,List.cons_append,List.length_cons,Nat.mul_add,
      Nat.mul_one,steps,List.length_cons,List.length_nil]
    exact ⟨trivial,by omega⟩

end Carry

end
end FastLDMI.Gliding
