import FastLDMI.Global.Manual.Unique

/-! # An exact dictionary of all previous subtrees -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A : Node V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}


abbrev Book (V K : Type) := Slate.Index V (Option (Node V K))

def catalog (v : Axis V) (S : Script V W K) := do
  let z ← Slate.empty v (none : Option (Node V K))
  roll S ref z fun b y => do
    let a ← ref b.toNode
    let h ← ref a.hub
    let n ← ref b.n
    record y h n (some a)

def written (S : Script V W K) :=
  S.foldr (fun b y => change y b.hub b.n (some b.toNode)) (fun _ _ => none)

theorem catalog_val (v : Axis V) (S : Script V W K) :
    (catalog v S).val = written S := by
  simp [catalog,roll_val,Slate.empty_val,record_val,written]

theorem catalog_time (v : Axis V) (S : Script V W K) :
    (catalog v S).time ≤ 8+v.len*(19+v.len*5)+S.length*26 := by
  unfold catalog
  rw [bind_time]
  have t := Slate.empty_time v (none : Option (Node V K))
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right t 1) (roll_le _ _ _ (n:=1) (m:=19)
    (fun _ => le_rfl) (fun _ _ => le_rfl)))
  omega

def Stores (book : Book V K) (C : Finset V) (x : Store V K) :=
  ∀ i k A, book i k = some A ↔ Member C x A ∧ A.key = (i,k)

theorem wrote (ok : written S i n = some A) :
    ∃ b ∈ S, b.toNode = A ∧ b.hub = i ∧ b.n = n := by
  induction S with
  | nil => cases ok
  | cons b S ih =>
    change change (written S) b.hub b.n (some b.toNode) i n = _ at ok
    by_cases v : i = b.hub ∧ n = b.n
    · rw [v.1,v.2,Slate.same] at ok
      exact ⟨b,List.mem_cons_self,Option.some.inj ok,v.1.symm,v.2.symm⟩
    have t : i ≠ b.hub ∨ n ≠ b.n := by tauto
    rw [Slate.other _ _ t] at ok
    obtain ⟨j,g,y⟩ := ih ok
    exact ⟨j,List.mem_cons_of_mem _ g,y⟩

theorem active (ok : b ∈ S) : ∃ A, written S b.hub b.n = some A := by
  induction S with
  | nil => cases ok
  | cons e S ih =>
    change ∃ A, change (written S) e.hub e.n (some e.toNode) b.hub b.n = some A
    by_cases v : b.hub = e.hub ∧ b.n = e.n
    · rw [v.1,v.2,Slate.same];exact ⟨_,rfl⟩
    have t : b.hub ≠ e.hub ∨ b.n ≠ e.n := by tauto
    rw [Slate.other _ _ t]
    exact ih ((List.mem_cons.mp ok).resolve_left (by rintro rfl; exact v ⟨rfl,rfl⟩))

variable {U₀ : Store V K}

theorem wrote_node (w : Whole v γ d C U₀ S) (y : written S i n = some A) :
    Member C U₀ A ∧ A.key = (i,n) := by
  obtain ⟨b,s,rfl,rfl,rfl⟩ := wrote y
  obtain ⟨x,t⟩ := w.locate s
  exact ⟨t,Prod.ext rfl x.symm⟩

theorem Whole.catalog (w : Whole v γ d C U₀ S) (r : Forest P (inside C) U₀ L) :
    Stores (written S) C U₀ := by
  intro i n A
  refine ⟨wrote_node w,?_⟩
  rintro ⟨m,y⟩
  obtain ⟨b,s,rfl⟩ := w.reach m
  obtain ⟨z,e⟩ := active s
  have q : (b.hub,b.n) = (i,n) := by rw [(w.locate s).1];exact y
  rw [show b.hub = i from congrArg Prod.fst q,show b.n = n from congrArg Prod.snd q] at e
  obtain ⟨a,t⟩ := wrote_node w e
  exact (a.unique r m (t.trans y.symm)) ▸ e

theorem Whole.length (w : Whole v γ d C U₀ S) (r : Forest P (inside C) U₀ L) :
    S.length ≤ 2*C.card := by
  obtain ⟨l,s,t,w₁,rfl⟩ := w.layout
  rw [length_sum t]
  exact (sum_le_sum fun i g => (w₁ i g).count).trans
    (Nat.le.intro ((total (by decide : 0<2) (partition r.toSurface))))

end
end FastLDMI.Global.Manual
