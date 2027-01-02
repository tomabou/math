import NR15.Root.DfsOutput

/-! Linear-time postorder of a sparse graph, with repeated edges allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR15.Run Finset
namespace Topology
open Flow
variable {F : Type} [Field F] [DecidableEq F] {n m i j k : ℕ}

variable {d u v : Output} {g : Graph} {p q : List Frame}
    {r : ℕ → ℕ} {l w : List ℕ} {S V : Finset ℕ}

abbrev Punch := Bool × ℕ × ℕ
def base : Graph := fun _ => Stack.empty 0
def add (g : Graph) (b : Punch) : Graph :=
  if b.1 then store g b.2.1 (Stack.put b.2.2 (g b.2.1)) else g

def graph (n : ℕ) (f : ℕ → Punch) :=
  NR53.scan base (fun k g => add g (f k)) n

variable {b : Punch}

theorem add_edge :
    Edge (add g b) i j ↔ Edge g i j ∨ b = (true,i,j) := by
  rcases b with ⟨_|_,a,b⟩
  · simp [add]
  by_cases h : i = a
  · subst i
    simp only [add,↓reduceIte,Edge,event,store_same,Stack.put,Prod.mk.injEq,
      true_and]
    constructor
    · rintro ⟨k,t,u⟩
      by_cases q : k = (g a).1
      · rw [q,store_same] at u; exact .inr u
      rw [store_other _ _ q] at u
      exact .inl ⟨k,by omega,u⟩
    rintro (⟨k,t,u⟩|rfl)
    · exact ⟨k,by omega,by rw [store_other _ _ t.ne,u]⟩
    exact ⟨_,Nat.lt_succ_self _,store_same ..⟩
  simp [add,Edge,event,store_other _ _ h,Ne.symm h]

theorem add_load : load (add g b) S ≤ load g S + 1 := by
  rcases b with ⟨_|_,a,b⟩
  · exact Nat.le_succ _
  by_cases m : a ∈ S
  · have e : load (add g (true,a,b)) (S.erase a) = load g (S.erase a) :=
      sum_congr rfl (fun i t => by simp [add,store_other _ _ (mem_erase.mp t).1])
    rw [← insert_erase m,load,load,sum_insert (notMem_erase _ _),sum_insert (notMem_erase _ _)]
    simp only [add,↓reduceIte,store_same,Stack.put] at *
    unfold load at *
    omega
  have t : load (add g (true,a,b)) S = load g S :=
    sum_congr rfl (fun i t => by
      simp [add,store_other _ _ (show i ≠ a from fun e => m (e ▸ t))])
  rw [t]; exact Nat.le_succ _

theorem graph_edge (f : ℕ → Punch) :
    Edge (graph n f) i j ↔ ∃ k < n, f k = (true,i,j) := by
  induction n with
  | zero => simp [Edge,graph,base,Stack.empty,scan]
  | succ n ih =>
    change Edge (add (graph n f) (f n)) i j ↔ _
    rw [add_edge,ih]
    constructor
    · rintro (⟨k,t,u⟩|q)
      · exact ⟨k,by omega,u⟩
      exact ⟨n,Nat.lt_succ_self _,q⟩
    rintro ⟨k,t,u⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp t with t|rfl
    · exact .inl ⟨k,t,u⟩
    exact .inr u

theorem graph_load (f : ℕ → Punch) (n : ℕ) : load (graph n f) S ≤ n + S.card := by
  induction n with
  | zero => simp [load,graph,base,Stack.empty,scan]
  | succ n ih =>
    change load (add (graph n f) (f n)) S ≤ _
    exact add_load.trans (by omega)

theorem pay_solution {J : Type} {a : J → Input} {T : J → ℝ} (b : Budget T)
    (m : ∀ i, ((a i).2.2:ℝ) ≤ T i) :
    Paid F a (fun i => solution (a i)) T := by
  let step := fun z : (Input × ℕ) × State => advance z.1.1.1 z.2
  have p : Fixed F step :=
    by unfold step; circuit
  have y := DNS.payScan (a:=a) (show Fixed F (fun x : Input => x.2.2) by circuit)
    (show Fixed F first by unfold first; simp only [seed,Packed,trail,Flow.Stack.repr]; circuit) p b m
  exact y.thenFixed (show Fixed F (fun z : State => Stack.pop 0 z.2.2) by circuit) b

end Topology
end NR15.Root.Flag
