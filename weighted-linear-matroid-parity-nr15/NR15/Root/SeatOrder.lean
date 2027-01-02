import NR15.Root.SeatFrame

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Seat
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Roll NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}


variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)} {l₀ : Section I F} {U₁ : List I}

variable {x : Desk} {y : Rows I F} {q₀ : Bool × ℤ}
local notation "venue" => rack x y q₀
local notation "posts" => Ico 2 (Prod.fst x)

variable (a₀ : Aligned x y)

include a₀
theorem Aligned.cuts (m : i ∈ posts) (p : j ∈ pegs x) (v : head x i ≤ floorAt x j)
    (l : floorAt x j < limit x i) : floorAt x j = head x i := by
  have u := a₀.each _ (base_member a₀ p).1
  have q := (a₀.each _ m).flat _ (mem_Ico.mpr ⟨v,l⟩)
  exact (u.flat _ u.start).1.symm.trans q.1

theorem Aligned.located : Located venue := by
  intro i m
  have d := a₀.each i m
  refine ⟨head x i,limit x i,d.self,d.low,d.top,?_,?_,fun _ p => a₀.cuts m p⟩
  · exact fun _ p => (Seat.floor (d.inside p)).trans (d.flat _ p).1
  cases e : arms x i
  · left
    intro j h
    obtain ⟨_,u,y⟩ := d.flat _ h
    change twin x j = 2*x.1-_
    simp [twin,slot,u,y,e]
  right
  intro j h
  have y := (d.flat _ h).2.2
  change twin x j = 2*x.1-_
  simp [twin,slot,y,e]

omit a₀
def listing (a b : ℕ) := (List.range' a (b-a)).reverse
def requests (x : Desk) (a b : ℕ) : Net.Plan :=
  (listing a b).map fun i => (i,twin x i)

def order (x : Desk) : Mem (ℕ × ℕ) :=
  tab (0,0) x.1 fun i => (x.1-1-i,twin x (x.1-1-i))

theorem listing_len (a b : ℕ) : (listing a b).length = b-a := by simp [listing]

theorem listing_mem : i ∈ listing a b ↔ i ∈ Ico a b := by
  simp only [listing,List.mem_reverse,List.mem_range'_1,mem_Ico]
  omega

theorem listing_get (p : a ≤ b) (m : i < (listing a b).length) :
    (listing a b)[i] = b-1-i := by
  simp only [listing,List.getElem_reverse,List.getElem_range',List.length_range']
  rw [listing_len] at m
  simp
  omega

theorem listing_app (ab : a ≤ b) (bc : b ≤ c) :
    listing b c ++ listing a b = listing a c := by
  unfold listing
  rw [←List.reverse_append,show c-a=b-a+(c-b) by omega,←List.range'_append_1,
    Nat.add_sub_of_le ab]

theorem requests_app (ab : a ≤ b) (bc : b ≤ c) :
    requests x b c ++ requests x a b = requests x a c := by
  unfold requests
  rw [←List.map_append,listing_app ab bc]

theorem request_member {v : ℕ × ℕ} (m : v ∈ requests x a b) :
    v.1 ∈ Ico a b ∧ v.2 = twin x v.1 := by
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
  exact ⟨listing_mem.mp u,rfl⟩

include a₀
theorem served : Index.Presents (order x) 0 (requests x 2 x.1) := by
  intro i m
  have t : i < (listing 2 x.1).length := by simpa only [requests,List.length_map] using m
  have h := t.trans_eq (listing_len ..)
  rw [order,zero_add,tab_in _ _ (by omega)]
  simp only [requests,List.getElem_map,listing_get a₀.base]

end NR15.Root.Seat
