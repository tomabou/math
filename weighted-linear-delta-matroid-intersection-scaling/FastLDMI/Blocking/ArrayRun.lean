import FastLDMI.Blocking.LinearIndex

/-!
Linear dense writes indexed by an axis. An array cell can initially
be uninitialized, as the traversal is proved to write every cell.
A bit vector and its support have the same representation. The
support conversion below is only its extensional interpretation.
-/

namespace FastLDMI.Blocking.Emit
open LDMI Finset MM

variable {X A : Type} [DecidableEq X]
    {x y : X} {m n : ℕ} {a : Axis X}

def fillLoop (f : X → Result A) (init : A) : List X → Result (X → A)
  | [] => ⟨fun _ => init,2+1+1⟩
  | i::L =>
    let t := f i
    let r := fillLoop f init L
    ⟨Function.update r.value i t.value,2+2+1+t.cost+1+r.cost+1⟩

theorem fillLoop_spec (f : X → Result A) (init : A) (L : List X)
    (h : ∀ i, (f i).cost ≤ n) :
    (∀ i ∈ L, (fillLoop f init L).value i = (f i).value) ∧
    (fillLoop f init L).cost ≤ 4+(7+n)*L.length := by
  induction L with
  | nil => exact ⟨fun _ h => by contradiction,by simp [fillLoop]⟩
  | cons i L ih =>
    obtain ⟨a,b⟩ := ih
    constructor
    · intro j m
      by_cases t : j = i
      · subst j; simp [fillLoop]
      simp only [fillLoop,Function.update_of_ne t]
      exact a j ((List.mem_cons.mp m).resolve_left t)
    have := h i
    simp only [fillLoop,List.length_cons,mul_add,add_mul,mul_one] at b ⊢
    omega

def fill (a : Axis X) (init : A) (f : X → Result A) :=
  let r := fillLoop f init a.indices
  (⟨r.value,1+3+r.cost⟩ : Result (X → A))

theorem fill_spec (a : Axis X) (init : A) (f : X → Result A)
    (g : X → A) (v : ∀ i, (f i).value = g i) (h : ∀ i, (f i).cost ≤ n) :
    (fill a init f).value = g ∧ (fill a init f).cost ≤ 8+(7+n)*a.len := by
  obtain ⟨p,b⟩ := fillLoop_spec f init a.indices h
  exact ⟨funext fun i => (p i (a.contains i)).trans (v i),by simp only [fill,Axis.len]; omega⟩

def bits [Fintype X] (v : X → Bool) := Finset.univ.filter fun i => v i

omit [DecidableEq X] in
@[simp] theorem bits_mem [Fintype X] (v : X → Bool) (i : X) :
    i ∈ bits v ↔ v i = true := by simp [bits]

def scan (a : Axis X) (f : X → Result Bool) :=
  let r := Seq.select f a.indices
  (⟨r.value,1+2+r.cost⟩ : Result (List X))

omit [DecidableEq X] in
theorem scan_le (a : Axis X) (f : X → Result Bool) (h : ∀ i, (f i).cost ≤ n) :
    (∀ i, i ∈ (scan a f).value ↔ (f i).value = true) ∧
      (scan a f).value.Nodup ∧ (scan a f).cost ≤ 6+(10+n)*a.len := by
  obtain ⟨v,c⟩ := Seq.select_le f a.indices (fun i => (f i).value) (fun _ => rfl) h
  simp only [scan,v,Axis.len]
  exact ⟨fun i => by simp [a.contains],a.nodup.filter _,by omega⟩

def cardinal (a : Axis X) (s : Finset X) : Result ℕ :=
  let r := scan a (fun i => ⟨decide (i ∈ s),1⟩)
  let z := Seq.count r.value
  ⟨z.value,2+r.cost+1+z.cost⟩

theorem cardinal_spec (a : Axis X) (s : Finset X) :
    (cardinal a s).value = s.card ∧ (cardinal a s).cost ≤ 12+16*a.len := by
  let f := fun i => (⟨decide (i ∈ s),1⟩ : Result Bool)
  obtain ⟨p,d,c⟩ := scan_le (n:=1) a f (fun _ => le_rfl)
  have e : (scan a f).value.toFinset = s := by ext i; simp [p,f]
  have eq := List.toFinset_card_of_nodup d
  rw [e] at eq
  have len : (scan a f).value.length ≤ a.len := by
    rw [← eq,← e]
    apply le_trans (card_le_card _)
      (show a.indices.toFinset.card ≤ a.len from (List.toFinset_card_of_nodup a.nodup).le)
    exact fun i _ => List.mem_toFinset.mpr (a.contains i)
  change ((Seq.count (scan a f).value).value = _) ∧ 2+(scan a f).cost+1+
    (Seq.count (scan a f).value).cost ≤ _
  rw [Seq.count_eq]
  exact ⟨eq.symm,by simp only; omega⟩

end FastLDMI.Blocking.Emit
