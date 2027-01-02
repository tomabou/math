import NR15.Root.SeatPalette
import NR15.Root.SeatPay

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

variable {L L' : List (Section I F)} {A A' : Block I F}

def tickets (y : Rows I F) (a b : ℕ) := (listing a b).map y
def tokens (y : Rows I F) (a b : ℕ) : List (Net.Token I F) :=
  (listing a b).map (fun i => (y i,i))

def kind : Section I F → Bool
  | .first .. => false
  | .second .. => true

inductive Typed (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) :
    Section I F → Block I F → Prop where
  | lower {S : Finset I} {f : I → F} {i : I} {W : Sequence I F}
      (normal : Normal K h S f ρ W)
      (lex : LexNormal K h S f ρ W)
      (independent : LinearIndependent F (NR15.Flag.Ordered.TF.emitted W))
      (size : W.length + 1 = S.card) :
      Typed K h ρ (.first S i f) (W.map (rename (frame (axis F i))))
  | star {S : Finset I} {i : I} {l : List I}
      (arms : Arms h ρ S i l) :
      Typed K h ρ (.second S i) (l.map (rowArm F i))

structure Seated (K : Matrix I I F) (h : I → I) (ρ : I → ℕ)
    (x : Desk) (y : Rows I F) (a b : ℕ) (l : Section I F) : Prop where
  valid : 2 ≤ a ∧ a ≤ b ∧ b ≤ x.1
  dots : ∀ i ∈ Ico a b, (x.2 i).1 = (kind l,a,b)
  pair : kind l = false → ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, outbound x i = outbound x j
  type : Typed K h ρ l (tickets y a b)

inductive Fitted (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (x : Desk) (y : Rows I F) :
    ℕ → ℕ → List (Section I F) → Prop where
  | nil (a : ℕ) (p : 2 ≤ a) (q : a ≤ x.1) : Fitted K h ρ x y a a []
  | cons {a b c : ℕ} {l : Section I F} {L : List (Section I F)}
      (entry : Seated K h ρ x y a b l) (rest : Fitted K h ρ x y b c L) :
      Fitted K h ρ x y a c (l::L)

theorem ticket_iff : t ∈ tokens y a b ↔ t.2 ∈ Ico a b ∧ y t.2 = t.1 := by
  constructor
  · intro m
    obtain ⟨i,p,rfl⟩ := List.mem_map.mp m
    exact ⟨listing_mem.mp p,rfl⟩
  exact fun ⟨m,e⟩ => List.mem_map.mpr ⟨_,listing_mem.mpr m,Prod.ext e rfl⟩

theorem ticket_list : (tokens y a b).map Prod.fst = tickets y a b := by
  rw [tokens,List.map_map]
  rfl

theorem transits : Net.inquire (tokens y a b) (twin x) = requests x a b := by
  rw [Net.inquire,tokens,List.map_map]
  rfl

theorem ticket_mem (m : i ∈ Ico a b) : y i ∈ tickets y a b :=
  List.mem_map_of_mem (listing_mem.mpr m)

theorem arm_unique (z : Arms owner ρ S j₀ U₁) : U₁.Nodup :=
  z.order.imp (fun e => e.2)

theorem arm_size (z : Arms owner ρ S j₀ U₁) : U₁.length + 1 = S.card := by
  have eq : U₁.toFinset = S.erase j₀ := by ext; simp [z.all,and_comm]
  have m : S.card ≠ 0 := card_ne_zero.mpr ⟨j₀,z.star.mem⟩
  rw [← List.toFinset_card_of_nodup (arm_unique z),eq,card_erase_of_mem z.star.mem]
  omega

theorem Typed.count (z : Typed K owner ρ l₀ A) : A.length + 1 = l₀.axes.card := by
  cases z with
  | lower _ _ _ s => rw [List.length_map]; exact s
  | star a => rw [List.length_map]; exact arm_size a

theorem Typed.common (z : Typed K owner ρ l₀ A) {i j : Item I (Gate I F)}
    (m : i ∈ A) (q : j ∈ A) :
    (kind l₀ = true → i.1.1 = j.1.1) ∧
    (kind l₀ = false → i.1.2 = j.1.2) := by
  cases z <;>
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m <;>
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp q <;>
    simp [kind,rowArm,rename,frame]

end NR15.Root.Seat
