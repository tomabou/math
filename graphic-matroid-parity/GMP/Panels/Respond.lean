import GMP.Panels.Signs

/-!
# Removing up to two colors at one depth
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Dispatch Stack Finset

variable {S : Type} {n d : ℕ} (q : Directory S)

def respond (p : Desk S × ℕ × Sample) : Run (Desk S) :=
  branch (Cost.eq p.2.2.1 1)
    (fun _ => Colors.retire q (p.1,p.2.1,p.2.2.2.1)) (fun _ => ret p.1)

def reply (p : Desk S × ℕ × Sample × Sample) : Run (Desk S) :=
  Cost.bind (frame (respond q) ((p.2.1,p.2.2.2),p.1,p.2.1,p.2.2.1)) fun t =>
  respond q (t.2,t.1)

theorem respond_checked : Checked Bit (respond q) := by certify_cost [retire_checked q]
theorem reply_checked : Checked Bit (reply q) := by certify_cost [Checked.frame (W := ℕ × Sample) (respond_checked q),respond_checked q]

variable {q} {u v w : Front (Fin n)} {x y : Sample} {E F : Option (Fin n)}
  {C : Catalog q n} {s : Desk S}

theorem retired_mass (u : Front (Fin n)) (i : Fin n) : (u.retire i).mass ≤ u.mass := by
  unfold Front.mass
  apply Nat.add_le_add_right
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(u.refines_retire i).kept _ (mem_filter.mp hj).2⟩

def Removed (u v : Front (Fin n)) (E : Option (Fin n)) : Prop :=
  v.tint = u.tint ∧ ∀ a, v.keep a = true ↔ u.keep a = true ∧ E ≠ some (u.tint a)

theorem Sign.respond (sig : Sign u C.level d E x) (valid : Fits C u s) :
    let t := Commit.respond q (s,d,x)
    ∃ v, Fits C v t.1 ∧ Removed u v E ∧ t.2 + fund C v t.1 ≤ fund C u s + 7 := by
  cases sig with
  | skip =>
    simp only [Commit.respond,branch,Cost.eq,many,show (2:ℕ) ≠ 1 by decide,
      decide_false,Bool.false_eq_true,ite_false,ret]
    exact ⟨u,valid,⟨rfl,by simp⟩,by omega⟩
  | fire i level k c =>
    subst d
    obtain ⟨ok,pay⟩ := valid.retire k
    simp only [Commit.respond,branch,Cost.eq,decide_true,ite_true]
    refine ⟨u.retire i,ok,⟨rfl,?_⟩,?_⟩
    · intro a
      simp [Front.retire,ne_comm,and_comm]
    · have lower := Nat.mul_le_mul_left (rate C) (Nat.mul_le_mul_left 2 (retired_mass u i))
      unfold fund
      omega

def BothRemoved (u v : Front (Fin n)) (E F : Option (Fin n)) : Prop :=
  v.tint = u.tint ∧ ∀ a, v.keep a = true ↔ u.keep a = true ∧ E ≠ some (u.tint a) ∧ F ≠ some (u.tint a)

theorem Sign.reply (l : Sign u C.level d E x) (r : Sign u C.level d F y)
    (valid : Fits C u s) (sep : ∀ D, E = some D → F ≠ some D) :
    let t := Commit.reply q (s,d,x,y)
    ∃ v, Fits C v t.1 ∧ BothRemoved u v E F ∧ t.2 + fund C v t.1 ≤ fund C u s + 15 := by
  obtain ⟨v,ok,⟨tint,keep⟩,cost⟩ := l.respond valid
  have r' := r.preserve tint (fun a _ ha eq =>
    (keep a).mpr ⟨ha,fun e => sep _ e eq⟩)
  obtain ⟨w,good,⟨tint',keep'⟩,cost'⟩ := r'.respond ok
  simp only [Commit.reply,Cost.bind,frame]
  refine ⟨w,good,⟨tint'.trans tint,?_⟩,by omega⟩
  intro a
  rw [keep',tint,keep,and_assoc]

end GMP.Panels.Commit
