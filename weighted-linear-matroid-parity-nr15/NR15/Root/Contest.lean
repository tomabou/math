import NR15.Root.Challenge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

abbrev Session := ℕ × Mem Bool
abbrev Contest (F : Type) := Session × (ℕ × ℕ) × Core F
def vs (n : ℕ) (mask : Mem Bool) (i j : ℕ) (r : Core F) : Contest F :=
  ((n,mask),(i,j),r)
def prepared (a : Contest F) : ℕ × ℕ :=
  if a.1.2 a.2.1.1 then a.2.1 else (a.2.1.2,a.2.1.1)
def ordinary (a : Contest F) := (!a.1.2 a.2.1.1) && (!a.1.2 a.2.1.2)
def heated (a : Contest F) :=
  !(decide (ask a.2.2 a.2.1.1 = ask a.2.2 a.2.1.2))
def markAt (i : ℕ) := put DNS.Book.zero i
def callAt (a : Contest F) :=
  (launch a.2.2 zero a.2.1.1 a.2.1.2 (markAt a.2.1.1),3*a.1.1)
def race (F : Type) [Field F] [DecidableEq F] :=
  (Job.step (F:=F) callAt (by circuit)).seq <|
    ((dispatch F).loop busy (by circuit)).seq (Job.step Prod.fst (by circuit))
def raw (a : Contest F) :=
  let i := (prepared a).1
  let j := (prepared a).2
  !(a.1.2 j) && !(a.2.2.2.1.1.2 i)
def shotAt (a : Contest F) :=
  let r := a.2.2.1
  let j := (prepared a).2
  (route (linksOf r) 0 (linksOf r j) (markAt a.2.1.1),2*count (chart r)+1)
def firedAt (a : Contest F × DNS.Book) : Core F :=
  let r := a.1.2.2
  let i := (prepared a.1).1
  (r.1,kill r.2.1 i,record r.2.2 (direct F i) (put (put a.2 0) 1))
def shoot (F : Type) [Field F] [DecidableEq F] : Job F (Contest F) (Core F) :=
  ((follow F).along shotAt (by circuit)).seq (Job.step firedAt (by circuit))

def idle (F : Type) [Field F] [DecidableEq F] : Job F (Contest F) (Core F) :=
  Job.step (fun a => a.2.2) (by circuit)
def contestHeight (a : Contest F) := height a.2.2.1
theorem heated_fast : Quick F contestHeight (heated (F:=F)) := by
  unfold heated ask leader root; quick
def compete (F : Type) [Field F] [DecidableEq F] : Job F (Contest F) (Core F) :=
  Job.toggle ordinary (by circuit)
    (((Job.fast contestHeight heated heated_fast).along id (by circuit)).seq
      (Job.toggle Prod.snd (by circuit)
        ((Job.step Prod.fst (by circuit)).seq (race F))
        ((Job.step Prod.fst (by circuit)).seq (idle F))))
    (Job.toggle raw (by circuit) (shoot F) (idle F))

theorem good_mark (i : ℕ) : DNS.Book.Good (markAt i) {i} := put_ok DNS.Book.empty i

theorem trivial (i j : ℕ) (e : 0 < m) :
    (idle F).Runs (vs n mask i j c₀) c₀ m := ⟨rfl,e⟩

theorem race_ok (u : Travel F (launch c₀ zero i j (markAt i)) (c₁,zero) m d₁)
    (w : d₁ ≤ 3*n) :
    (race F).Runs (vs n mask i j c₀) c₁ (m+1) :=
  ⟨_,⟨rfl,Nat.succ_pos _⟩,(c₁,zero),⟨rfl,m,d₁,u,w,le_rfl⟩,⟨rfl,Nat.succ_pos _⟩⟩

theorem shot_ok (e : prepared (vs n mask a₁ a₂ c₀) = (i,j))
    (p : Active n X D σ h x α c₀ c) (m : j ∈ x.named)
    (w : Hot X D σ (x.cols j)) (z : Chain X x.cols (x.cols j) P) :
    ∃ u, (shoot F).Runs (vs n mask a₁ a₂ c₀)
      (c₀.1,kill c₀.2.1 i,u) (rate h σ) ∧
      More c₀.2.2 u (raises {a₁} (fired F i P)) := by
  obtain ⟨v,d⟩ := p.stock.grades
  obtain ⟨a,b,g⟩ := d.chain (h:=h) p.stock.parents (p.frame.no false) z
    (p.stock.data _ m w).2 (w false) (good_mark a₁)
  refine ⟨_,⟨(vs n mask a₁ a₂ c₀,a),⟨rfl,?_⟩,?_,rate_pos ..⟩,
    write_one (mark:=put (put a 0) 1) _ (direct F i) ?_⟩
  · rw [shotAt,e]; change (follow F).Runs (_,2*count (chart c₀.1)+1) _ _
    rw [p.stock.chart]; exact b
  · simp only [firedAt,e]; rfl
  simpa [shell,normal] using put_ok (put_ok g 0) 1

end NR15.Root.Index
