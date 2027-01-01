import FastLDMI.Window.Cache.New

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Agenda

def full (Q : Agenda V) : Result (Agenda V) :=
  let a := Desk.blank Q.index true
  ⟨{Q with mask := a.value,jobs := Q.index.list,assist := Q.index.list},
    a.cost+steps [.read,.read,.read,.jump,.read,.write,.read,.read,.read,.write,
      .read,.read,.read,.write,.read,.write,.read,.write,.read,.write]⟩

theorem Good.full {m : V → V} (v : Q.Good m P R) :
    Q.full.value.Good m univ univ ∧ Q.full.cost ≤ 28+9*Fintype.card V := by
  obtain ⟨x,y⟩ := Desk.blank_ok Q.index true
  rw [Index.length] at y
  simp only [Agenda.full,x,steps,List.length_cons,List.length_nil]
  exact ⟨⟨v.nodup,v.family,by simp,Q.index.complete,Q.index.complete⟩,by omega⟩

end Agenda

def Notebook.finish (y : Notebook V K) (e : Bank V K) (p : Keys V) (w : V → Record V) :=
  let v := y.agenda.index
  let r := Desk.coverAll e p w v.list y.state
  let d := r.value.clear v e.hub
  let q := y.agenda.full
  let x := q.value.close e p d.value v.list
  (⟨x.value,r.cost+d.cost+q.cost+x.cost+steps [.read,.read,.read,.write,.read,.read,.read,
      .read,.read,.read,.jump,.read,.write,.read,.read,.read,.read,.jump,.read,.write,
      .read,.read,.jump,.read,.write,.read,.read,.read,.read,.read,.read,.read,.jump,
      .read,.write]⟩ : Result (Desk V K))

private theorem last_cost {x n a b c y r k g κ : ℕ}
    (w : x ≤ 4+unit κ*(n+n*k)) (o : a ≤ 23+27*n)
    (v : b ≤ 28+9*n) (u : c ≤ unit κ*(n+2+r))
    (p : k ≤ g) (m : r ≤ y) :
    x+a+b+c+35 ≤ unit κ*(4*(n+1)+n*g+y) := by
  have h := minimum κ
  have j := Nat.mul_le_mul_right n h
  have k := Nat.mul_le_mul_left (unit κ) (Nat.mul_le_mul_left n p)
  have t := Nat.mul_le_mul_left (unit κ) m
  simp only [mul_add,mul_one] at w u ⊢
  rw [mul_left_comm (unit κ) 4 n]
  omega

theorem Front.finish (v : Front C z E M q c p κ n P R s y)
    (u : Registry D s g w) :
    let x := y.finish C.now p w
    let N := Fintype.card V
    ∃ t, Evolve D s t ∧ Context M q c p t ∧ t.Closed M ∧ x.value.Plays D t univ p ∧
      Progress q s t N (N+N) ∧
      x.cost ≤ unit κ*(4*(N+1)+N*(size t-size s)+rate q s t N (N+N)) := by
  let a := y.agenda.index
  let N := Fintype.card V
  have x : Seen M q c p R g w a.list s y.state :=
    ⟨v.operating.context,v.operating.program,u,fun i _ => a.contains _⟩
  obtain ⟨j,e,b,h⟩ := x.cover v.book.now
  obtain ⟨r,q₀⟩ := e.clear a
  obtain ⟨u₁,v₁⟩ := v.good.full
  have w₀ : Load y.agenda.full.value D univ univ N (N+N) :=
    ⟨u₁,a.length.le,Nat.add_le_add_left a.length.le _⟩
  obtain ⟨t,l,d,z,k,g₀⟩ := r.close (l := a.list) w₀ (fun i _ _ => a.contains _) v.book.now
  have t₁ : t.Closed M := ⟨z.valid,fun _ => z.quiet _ (mem_univ _),fun _ => z.done _ (mem_univ _)⟩
  have t₂ := b.step.then_go l
  have c₁ := claim_all u v.clean.valid t₁ t₂.persists
  have q := (b.price _ _ _).chain k
  have y₀ : a.list.length = N := a.length
  rw [← Index.list_sum _ a.nodup,a.complete,y₀] at h
  rw [y₀] at g₀
  rw [a.length] at q₀
  simp only [Notebook.finish,v.book.now.hub]
  refine ⟨t,t₂,d.context,t₁,d.program,q.1,?_⟩
  exact last_cost h q₀ v₁ g₀ c₁ (by rw [q.2]; exact Nat.le_add_left _ _)

end
end FastLDMI.Gliding
