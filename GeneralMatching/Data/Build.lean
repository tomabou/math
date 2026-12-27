import GeneralMatching.Data.TraversalCode

/-! 各行から一つの値を作り、対応する添字の位置に格納する。 -/
namespace GM
open WM Peel
noncomputable section

variable {α β : Type}
def build (n : ℕ) (l : List α) (f : α → ℕ × β) := Trie.table n (l.map f)

theorem Catalog.build {S : Nodes} {n : ℕ} {l : List α} {row : ℕ → α} {v : ℕ → β}
    {f : α → ℕ × β} (h : Catalog S row l) (sm : Short n S)
    (eq : ∀ i ∈ S, f (row i) = (i,v i)) :
    RealizesAt n (GM.build n l f) S v :=
  (h.map_eq eq).table sm

end
end GM
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section
variable {Γ α β : Type}

def each {f : Γ × α → β} (p : Code ℝ f) :
    Code ℝ (fun x : Γ × List α => x.2.map fun i => f (x.1,i)) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq p)

theorem each_time {f : Γ × α → β} (p : Code ℝ f) (x : Γ) (l : List α) (k : ℕ)
    (h : ∀ i ∈ l, p.time (x,i) ≤ k) :
    (each p).time (x,l) ≤ (k+55)*l.length+10 := by
  unfold each
  apply le_trans (map_le _ _ _ (k+12) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i hi; have := h _ hi; scalar_time; omega

theorem each_pay {f : Γ × Named → β} (p : Code ℝ f) (x : Γ) (l : Listing) (b k : ℕ)
    (h : ∀ i ∈ l, p.time (x,i) ≤ b*i.2.length+k) :
    (each p).time (x,l) ≤ (k+55)*l.length+b*cells l+10 := by
  have eq : (l.map (fun a => b*a.2.length+(k+12))).sum = b*cells l+(k+12)*l.length := by
    clear h
    induction l with
    | nil => simp [cells]
    | cons a l ih =>
      simp only [cells,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
      omega
  unfold each
  apply le_trans (map_pay _ _ _ (fun a => b*a.2.length+(k+12)) ?_)
  · scalar_time; rw [eq]; simp only [Nat.add_mul]; omega
  · intro i hi; have := h _ hi; scalar_time; omega

def selectRows {f : Γ × α → Bool} (p : Code ℝ f) :
    Code ℝ (fun x : Γ × List α => x.2.filter fun i => f (x.1,i)) :=
  arg.snd.filter ((arg.fst.fst.pair arg.snd).seq p)

theorem selectRows_time {f : Γ × α → Bool} (p : Code ℝ f) (x : Γ) (l : List α) (k : ℕ)
    (h : ∀ i ∈ l, p.time (x,i) ≤ k) :
    (selectRows p).time (x,l) ≤ (k+62)*l.length+10 := by
  unfold selectRows
  apply le_trans (filter_le _ _ _ (k+12) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i hi; have := h _ hi; scalar_time; omega

def build {f : Γ × α → ℕ × β} (p : Code ℝ f) :
    Code ℝ (fun x : ℕ × Γ × List α => GM.build x.1 x.2.2 (fun a => f (x.2.1,a))) :=
  (arg.fst.pair (arg.snd.seq (each p))).seq Trie.P.table

theorem build_time {f : Γ × α → ℕ × β} (p : Code ℝ f) (n : ℕ) (x : Γ) (l : List α) (k : ℕ)
    (h : ∀ i ∈ l, p.time (x,i) ≤ k) :
    (build p).time (n,x,l) ≤ (231*n+k+165)*l.length+30 := by
  have := each_time p x l k h
  have := Trie.P.table_time (W:=ℝ) n (l.map (fun a => f (x,a)))
  unfold build; scalar_time; simp only [List.length_map,Nat.add_mul] at *; omega

theorem build_pay {f : Γ × Named → ℕ × β} (p : Code ℝ f) (n : ℕ) (x : Γ)
    (l : Listing) (b k : ℕ) (h : ∀ i ∈ l, p.time (x,i) ≤ b*i.2.length+k) :
    (build p).time (n,x,l) ≤ (231*n+k+165)*l.length+b*cells l+30 := by
  have := each_pay p x l b k h
  have := Trie.P.table_time (W:=ℝ) n (l.map (fun a => f (x,a)))
  unfold build; scalar_time; simp only [List.length_map,Nat.add_mul] at *; omega

end
end GM.P

