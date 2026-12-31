import Rank2.Internal.Alarm

/-! Two complete growth phases. Rebuild the deferred products
every L steps. The bound holds also when the machine stops early. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Transfer Pencil
open Bridge (Twin)
open Bridge.Storage (free refreshW refreshH succ_remainder)

variable {m d L b h j w H w' w₁ H₁ N s : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C : Mid m K} {c : Fin m → K} {z : Fin d → K} {W : Cells m K}
    {k : Fin m} {T : Ticket m}
    {F : Fast.Avoid d (Radar.size m) Radar.degree} {P : Polynomial ℕ}
    {G : Book.Rebuild m L} {q : Tail d m L}

def count (m s : ℕ) : Count := fun u => if u then m-(s-m) else m-s
def target (m s : ℕ) := decide (m ≤ s)

def current (hs : s+1 ≤ 2*m) : Fin m :=
  ⟨count m (s+1) (target m s),by
    unfold count target
    split
    · next e => simp only [decide_eq_true_eq] at e; omega
    · next e => simp only [decide_eq_true_eq] at e; omega⟩

theorem counts (m s : ℕ) (hs : s+1 ≤ 2*m) :
    Function.update (count m (s+1)) (target m s) ((current hs).val+1) =
      count m s := by
  funext u
  by_cases he : m ≤ s <;> cases u <;> simp [count,target,current,he] <;> omega

theorem full (m : ℕ) : count m 0 = (fun _ => m) := by funext u; cases u <;> simp [count]
theorem empty (m : ℕ) : count m (2*m) = (fun _ => 0) := by
  funext u; cases u <;> simp [count] <;> omega

def grow (G : Book.Rebuild m L) (F : Fast.Avoid d (Radar.size m) Radar.degree)
    (hL : 0 < L) (q : Tail d m L) : (s : ℕ) → s ≤ 2*m → Tail d m L
  | 0,_ => q
  | s+1,hs =>
    let i : Fin L := ⟨s%L,Nat.mod_lt _ hL⟩
    let v := turn F i (target m s) (current hs) (grow G F hL q s (by omega))
    if L ∣ s+1 then .seq (refresh G) v else v

def growW (m L w w₁ s : ℕ) := s*turnW m L w + s/L * refreshW m L w₁
def growH (m L b j N H₁ : ℕ) (P : Polynomial ℕ) :=
  max (turnH m L b j P) (refreshH N H₁ j)

theorem grow_ok (hm : Many K) (hf : Fast.Avoids F w P) (hg : MM.Valid G w₁ H₁)
    (hi : m*2+1 ≤ N) (hl : L*2 ≤ N) (hL : 0 < L)
    (hq : Closes g b h j z k c W T (fun _ => m) A C 0 q w' H)
    (s : ℕ) (hs : s ≤ 2*m) :
    Closes g b h j z k c W T (count m s) A C (s%L) (grow G F hL q s hs)
      (growW m L w w₁ s + w') (max (growH m L b j N H₁ P) H) := by
  induction s with
  | zero =>
    rw [grow,full,growW,Nat.zero_mod,Nat.zero_div,zero_mul,zero_mul,zero_add,zero_add]
    exact fun x hx => (hq x hx).weaken le_rfl (le_max_right ..)
  | succ s ih =>
    let i : Fin L := ⟨s%L,Nat.mod_lt _ hL⟩
    have hq' : Closes g b h j z k c W T
        (Function.update (count m (s+1)) (target m s) ((current hs).val+1)) A C i.val
        (grow G F hL q s (by omega)) (growW m L w w₁ s+w') (max (growH m L b j N H₁ P) H) := by
      rw [counts]; exact ih (by omega)
    have act {Y : Twin m L K} {S R : Mid m K} {f : Parents m}
        (ha : Good g b h j z k c W T f (count m (s+1)) A C Y S R)
        (hv : free Y (i.val+1)) :=
      ha.turn_ok hm hf hv (show count m (s+1) (target m s) = (current hs).val from rfl) hq'
    rintro _ ⟨f,Y,S,R,ha,hv,rfl⟩
    rw [grow]
    by_cases he : L ∣ s+1
    · simp only [he,ite_true]
      have ht := act ha.reset (fun p _ => Y.reset_vacant p)
      refine (Yields.seq (ha.refresh_ok hg hi hl) ht).weaken ?_ (by unfold growH; omega)
      unfold growW
      rw [Nat.succ_div,ite_eq_left he,Nat.succ_mul,Nat.succ_mul]
      omega
    · simp only [he,ite_false]
      rw [succ_remainder hL he] at hv
      refine (act ha hv).weaken ?_ (by unfold growH; omega)
      unfold growW
      rw [Nat.succ_div,ite_eq_right he,Nat.succ_mul,Nat.add_zero]
      omega

end Rank2.Internal.Star.Board
