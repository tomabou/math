import NR15.Root.Rebate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable (b₀ : Booking K owner f ρ G₀ e₀ o₀ R V X D v η x p J)
    (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)
    (p₀ : Index.Presents order 0 J)
    (c₀ : Fabric X D x w v L B line (tonesAt χ price))
    (z₀' : Stack.Lists g₁ (G₀.image e₀))

local notation "tick" => o₀ (e₀ k₀)
local notation "tokens" => Sheet.sequence x w v η L
local notation "ret" => response history o₀ v e₀
local notation "id₀" => chargeId history o₀
local notation "hit" => prizes B history o₀ order J.length

include b₀ d₀

local notation "mask" => remaining g₁ hit
local notation "awards" => medals B g₁ hit E₀

include c₀ p₀ z₀'

theorem Booking.plain :
    (Wires.plain awards).1.1 + G₀.card +
      (∑ k ∈ G₀, sourceTax x (order (o₀ (e₀ k))).2) ≤
      L.length + x.lead.card + Loom.tax X G₀ x p false + Loom.tax X G₀ x p true := by
  have c := count_loss z₀' (L:=L) (H₀:=hit)
    (fun _ m => by simpa [Sheet.sequence] using (b₀.record d₀ p₀ c₀ m).length)
    (fun _ m _ l => b₀.alone d₀ p₀ c₀ m l)
  have t := b₀.source d₀ p₀
  have r := b₀.exceptions d₀ p₀ c₀ true
  have s := b₀.exceptions d₀ p₀ c₀ false
  rw [exceptional G₀ e₀ hit χ] at c
  have h : (Wires.plain awards).1.1 ≤ w.free-x.free + (chosen mask 0 L).length :=
    c₀.paid false mask
  have := c₀.ready.grows.ext.later
  omega

theorem Booking.dense :
    (Wires.dense awards).1.1 + 2 * (∑ k ∈ G₀, reserved x (order (o₀ (e₀ k))).2) ≤
      x.account + Loom.tax X G₀ x p true := by
  have q (i) (m : i < J.length) := (d₀.charge m mask).2.1
  have h := debit_path (n:=J.length)
    (fun i => (A₀ i).account + loss w L mask (r₀ i) + Loom.tax X G₀ (A₀ i) p true)
    (fun k => 2 * reserved x (order (o₀ (e₀ k))).2)
    (fun i m => Nat.add_le_add (q i m) (b₀.tax d₀ m true)) b₀.inj
    (fun _ m => b₀.bound m) (fun _ m => b₀.dark d₀ p₀ c₀ z₀' m)
  rw [d₀.first,d₀.last,d₀.begin,d₀.finish,zero_add,← mul_sum] at h
  simp only [loss,List.take_length,List.take_zero,chosen,lights_empty,add_zero] at h
  have r : (Wires.dense awards).1.1 ≤ Index.fees w + w.lights (chosen mask 0 L) :=
    c₀.paid true mask
  have s : Index.fees w ≤ w.account := Nat.le_add_left _ _
  omega

end NR15.Root.Loom
