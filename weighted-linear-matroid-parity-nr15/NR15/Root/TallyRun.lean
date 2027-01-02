import NR15.Root.Chronology
import NR15.Root.Tally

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

variable (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)
include d₀

theorem Diary.tally {m : ℕ} (a : m ≤ J.length) (B : Pack F) (order : Mem (ℕ × ℕ)) :
    let v := (B,history,order)
    ∃ n, Job.Trace (Loom.tally F) v (page v 0) m (page v m) n ∧
      n+x.free = 1+m+(A₀ m).free+r₀ m := by
  let v := (B,history,order)
  induction m with
  | zero => exact ⟨_,.nil,by simp [d₀.first,d₀.begin]⟩
  | succ m ih =>
    obtain ⟨n,y,e⟩ := ih (by omega)
    have t : (Loom.tally F).Runs ((v,m),page v m) (page v (m+1)) (debit (history m)+1) :=
      ⟨(((v,m),page v m),tips v m),⟨rfl,rfl,le_rfl⟩,rfl,Nat.succ_pos _⟩
    obtain ⟨p,q,r⟩ := d₀.tick (i:=m) a
    refine ⟨_,.push y t,?_⟩
    simp only [debit,diffNames,diffLines,r]
    have := p.later
    omega

theorem Diary.run (B : Pack F) (order : Mem (ℕ × ℕ)) :
    let v := (B,history,order)
    (Loom.tally F).cycle.Runs ((v,J.length),page v 0) (page v J.length)
      (1+J.length+(w.free-x.free)+L.length) := by
  obtain ⟨n,p,q⟩ := d₀.tally le_rfl B order
  simp only [d₀.last,d₀.finish] at q
  exact Job.mono _ p.run (by omega)

end NR15.Root.Loom
