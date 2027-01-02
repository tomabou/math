import NR15.Root.RollPacket

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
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

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

def lineDot (Δ : Mem F × Grid F) (x y : Lamp) :=
  if y.2.1 || x.2.1 then -Δ.2 y.1 x.1 else 0

def Unitwise (w : Rack I F) (e : I → ℕ) :=
  ∀ j ∈ w.via, ∃ k, (w.wire (w.ptr j)).1 = e k ∧ w.vec (w.ptr j) = axis F k

structure Gauged (w : Rack I F) (K : Matrix I I F) (f : I → F)
    (Δ : Mem F × Grid F) : Prop where
  base : ∀ i ∈ w.pegs, Δ.1 (w.wire i).1 = w.baseRow K f i 0
  via : ∀ i ∈ w.pegs, ∀ j ∈ w.via, j < w.first i →
    lineDot Δ (w.wire i) (w.wire (w.ptr j)) = w.baseRow K f i j

variable (unit : Unitwise w e)
include store₀ s₁ token s rd p₀ unit

theorem gauges : Gauged w K f (packet v₁ f₁ pre) := by
  constructor
  · intro i m
    rw [Rack.zero]
    exact rd.load false f f₁ (fun i _ => token i) _ m (fun h => by cases h)
  intro i m j n h
  obtain ⟨k,key,vec⟩ := unit _ n
  have l := s.pointer _ n
  have z : χ k = (w.wire (w.ptr j)).2.1 := congrArg Prod.fst
    (p₀.wire _ l k (by simp [vec,axis]))
  unfold lineDot
  split
  next d =>
    have t : Lit (!(shade v₁ (e k))) (w.wire i).2.1 := by
      rw [store₀.color,z]
      cases y : (w.wire (w.ptr j)).2.1 <;> simp [Lit,y] at d ⊢
      exact d
    have r := rd.load _ (-K k) (matrix v₁ (e k))
      (fun j _ => by rw [store₀.input,s₁.form.entry];rfl) _ m t
    have u : e k ∈ RangeCheck.support (source v₁) := by
      rw [store₀.all.1]
      exact mem_image_of_mem _ (mem_univ _)
    rw [Rack.row (g:=0) n h,Rack.transit n,vec,emits_axis,key]
    change -Stack.spread (source v₁) (fun _ _ => 0) (lineRow v₁ pre)
      (e k) (w.wire i).1 = _
    rw [Stack.spread_on u]
    change -evaluate (chooseCode pre (!(shade v₁ (e k)))) (matrix v₁ (e k)) (w.wire i).1 = _
    rw [r,neg_dotProduct,neg_neg]
  next d =>
    symm
    by_contra v
    have g := congrArg Prod.fst (p₀.contact s m v)
    have j₀ := (mem_Ico.mp n).1
    have q : (w.wire i).2.1 = !(w.wire (w.ptr j)).2.1 := by
      simpa [terms,Rack.line,Rack.revTone,(show j ≠ 0 by omega)] using g
    rw [q] at d
    cases y : (w.wire (w.ptr j)).2.1 <;> simp [y] at d

end NR15.Root.Roll
