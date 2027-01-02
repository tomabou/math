import NR15.Root.TFAdvance

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

variable (val : Valid K h f ρ G e χ p x)
    (h₀ : inked K h ρ e χ p x.2.1 L u)

def Below (F : Type) [Field F] [DecidableEq F] (d n : ℕ) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {K : Matrix I I F} {h : I → I} {f : I → F}
    {ρ : I → ℕ} {G : Finset I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ} {x : Request F},
    Valid K h f ρ G e χ p x → bounded K x.2.2.1 (d-1) → 0 < d →
    logFactor (Fintype.card I + 1) ≤ n → Result K h f ρ G e χ p x (d-1) n

include val h₀
set_option maxHeartbeats 500000 in
theorem first_advance (v : Section.Cert K h (.first T i g))
    (b : Spells e (.first T i g) (A.2 m)) (z : m < A.1)
    (s : d ≤ n+2) (c : logFactor (sz+1) ≤ n)
    (lower : Below F d n) (sep : Disjoint T G)
    (tight : bounded K x.2.2.1 d)
    (fit : Flag.Small (Partition.cutoff sz G x.2.2.1) h (.first T i g : Section I F))
    (nz : ∃ j k, K j k ≠ 0)
    (grade : M1.Tint χ p (.first T i g)) :
    ∃ B : Batch F, inked K h ρ e χ p x.2.1 (L++[.first T i g]) (accept u B) ∧
      permitted G χ d T B ∧ Advance x A m u B (allowance χ G d n T) := by
  have q : 0 < d := by have o := tight.2 nz; omega
  have child := next_valid val h₀ v grade b
  have l : logFactor (Fintype.card T+1) ≤ n := by
    rw [Fintype.card_coe]
    exact le_trans (Nat.log_mono_right (by have e := card_le_univ T; omega)) c
  obtain ⟨t,y,r,k,p₁,p₂,Y,p₃⟩ :=
    lower child (depth_child v tight val.stars fit nz) q l
  let B := Seat.receive (receiveArg x (A.2 m) y)
  obtain ⟨pr,D,o⟩ := first_ready (d:=d) val h₀ v b Y q sep
  have w := allowed (u:=u) o pr s
  have l₀ : Wires.len y.1.1 + 1 ≤ seats n T.card := by
    have t : Wires.len y.1.1 + 1 = T.card := (congrArg Nat.succ o.len).trans o.type.count
    rw [t,seats]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have r₁ := first_job (x:=x) (A:=A) (m:=m) (u:=u) p₁
  have r₂ := merge_job (y:=y) (B:=B) (u:=u) (x:=x) (A:=A) (m:=m) rfl l₀ w
  refine ⟨B,h₀.step o,pr,?_⟩
  intro y' j w'
  have e : (machine F).done (set x A m u) = false := decide_eq_false (not_le.mpr z)
  have b₁ := p₃.trans (smaller (G:=G) q ⟨i,v.atPin⟩ sep)
  exact (Nest.Work.node e b.2.1 r₁ p₂ r₂ w').inc (by unfold allowance; omega)

end NR15.Root.TF
