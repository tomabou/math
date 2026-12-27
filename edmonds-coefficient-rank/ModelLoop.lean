import ModelBasic

/-!
# Certificates for array construction, scans and bounded iteration

The price of a loop is derived here from its individual executions.
In particular a scan uses all its trials, even if an early one succeeds.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
open Carrier

theorem body_le_loop (b w n : ℕ) : b ≤ (n+1)*(b+w+2) := by
  rw [Nat.succ_mul]
  omega

theorem Outcome.good_table {ι Y : Type} [Fintype ι] [Index ι]
    {b h scale : ℕ} (pos : 1 ≤ scale)
    {body : ι → Outcome Y} {Q : ι → Y → Prop}
    (good : ∀ i, (body i).Good (Q i) (b*scale) h) :
    (table body).Good (fun v => ∀ i, Q i (v i))
      ((Fintype.card ι+1)*(b+Index.width ι+2)*scale) h := by
  refine ⟨fun i => (good i).ok, ?_, Finset.sup_le (fun i _ => (good i).height)⟩
  let f := fun i => (body i).steps + Index.width ι + 2
  let d := (b+Index.width ι+2)*scale
  have hs : ∑ i, f i ≤ Fintype.card ι * d := by
    suffices g : ∀ i ∈ Finset.univ, f i ≤ d by
      simpa only [Finset.card_univ, smul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ f d g
    intro i _
    unfold f d
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (good i).time (Nat.le_mul_of_pos_right _ pos))
      (Nat.le_mul_of_pos_right _ pos)
  have hd : 1 ≤ d := Nat.le_trans (by exact Nat.succ_pos _) (Nat.le_mul_of_pos_right _ pos)
  change 1 + ∑ i, f i ≤ _
  rw [Nat.mul_assoc, Nat.succ_mul, Nat.add_comm 1]
  exact Nat.add_le_add hs hd

theorem Outcome.good_seek {ι X Y : Type} {f : ι → Option X}
    {body : ι → Outcome (Option Y)} {r : X → Y → Prop} {b scale h : ℕ}
    (pos : 1 ≤ scale)
    (good : ∀ i, (body i).Good (optRel r (f i)) (b*scale) h)
    (w : ℕ) (l : List ι) :
    (seek body w l).Good (optRel r (l.findSome? f)) ((l.length+1)*(b+w+2)*scale) h := by
  induction l with
  | nil =>
    exact ⟨True.intro, pos.trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))), Nat.zero_le _⟩
  | cons i l ih =>
    refine ⟨?_,?_,max_le (good i).height ih.height⟩
    · have ok := (good i).ok
      rw [List.findSome?_cons,seek]
      cases e : f i <;> cases v : (body i).value <;> rw [e,v] at ok
      · exact ih.ok
      · exact False.elim ok
      · exact False.elim ok
      · exact ok
    · change (body i).steps + (seek body w l).steps + w + 2 ≤ _
      rw [List.length_cons,Nat.succ_mul (l.length+1),Nat.add_mul (_*_),
        Nat.add_mul (b+w),Nat.add_mul b]
      have := Nat.le_mul_of_pos_right w pos
      have := (good i).time
      have := ih.time
      omega

namespace Cert
variable {F X Y ι κ : Type} [Field F] [Height F] [Carrier F X] [Carrier F Y]
    {P : X → Prop} {a b : ℕ}

private theorem tab_work {body b scale : ℕ} (h : body ≤ b*scale) (hs : 1 ≤ scale)
    (n w : ℕ) : (n+1)*(body+w+2) ≤ (n+1)*(b+w+2)*scale := by
  rw [Nat.mul_assoc,Nat.add_mul (b+w) 2,Nat.add_mul b w]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add h (Nat.le_mul_of_pos_right _ hs)) (Nat.le_mul_of_pos_right _ hs))

section Finite
variable [Fintype ι] [Index ι]

def tab {f : X → ι → Y}
    (h : Cert F (fun p : X × ι => P p.1) (fun p => f p.1 p.2) b) :
    Cert F P f ((Fintype.card ι+1)*(b+Index.width ι+2)) where
  lower A := ⟨.tab (h.lower A).code,
      (h.lower A).noField,
      .tab (h.lower A).safe,
      tab_work (h.lower A).work_le A.positive _ _,by
    intro hc x hx u hu
    have le := (body_le_loop _ _ _).trans hc
    have r := fun i : ι => (h.lower A).spec le (x,i) hx (u,i)
      ⟨hu,(Carrier.index_iff A.repr i i).mpr rfl⟩
    exact Outcome.good_table (Q := fun i => rel A.repr (f x i)) A.positive r⟩

def mat [Fintype κ] [Index κ] {f : X → Matrix ι κ Y}
    (h : Cert F (fun p : X × ι × κ => P p.1) (fun p => f p.1 p.2.1 p.2.2) b) :
    Cert F P f ((Fintype.card ι*Fintype.card κ+1)*(b+Index.width (ι × κ)+2)) where
  lower A := ⟨.mat (h.lower A).code,
      (h.lower A).noField,
      .mat (h.lower A).safe,
      by
        rw [← Fintype.card_prod]
        exact tab_work (h.lower A).work_le A.positive _ _,by
    intro hc x hx u hu
    have le := (body_le_loop _ _ _).trans hc
    have r := fun p : ι × κ => (h.lower A).spec le (x,p) hx (u,p)
      ⟨hu,(Carrier.index_iff A.repr p p).mpr rfl⟩
    have z := Outcome.good_table (ι := ι × κ) (Q := fun p : ι × κ => rel A.repr (f x p.1 p.2))
      (body := fun p => (h.lower A).code.run (u,p)) A.positive r
    rw [← Fintype.card_prod]
    exact ⟨fun i j => z.ok (i,j),z.time,z.height⟩⟩

def scan {f : X → ι → Option Y}
    (h : Cert F (fun p : X × ι => P p.1) (fun p => f p.1 p.2) b) :
    Cert F P (fun x => Index.scan (f x)) ((Fintype.card ι+1)*(b+Index.width ι+2)) where
  lower A := ⟨.scan (h.lower A).code,
      (h.lower A).noField,
      .scan (h.lower A).safe,
      tab_work (h.lower A).work_le A.positive _ _,by
    intro hc x hx u hu
    have le := (body_le_loop _ _ _).trans hc
    have r := fun i : ι => (h.lower A).spec le (x,i) hx (u,i)
      ⟨hu,(Carrier.index_iff A.repr i i).mpr rfl⟩
    have t := Outcome.good_seek (f := f x) (ι := ι) (r := rel A.repr)
      (body := fun i => (h.lower A).code.run (u,i)) A.positive r
      (Index.width ι) (Index.enum ι)
    rw [Index.length_enum] at t
    exact t⟩

end Finite

def loop {init : X → Y} {step : X → Y → Y} (m : ℕ)
    (I : ℕ → X → Y → Prop) (initial : Cert F P init a)
    (hi : ∀ x, P x → I 0 x (init x))
    (body : Cert F (fun p : X × Y => P p.1 ∧ ∃ i < m, I i p.1 p.2)
      (fun p => step p.1 p.2) b)
    (hs : ∀ i < m, ∀ x, P x → ∀ y, I i x y → I (i+1) x (step x y)) :
    Cert F P (fun x => (step x)^[m] (init x)) (a+(m+1)*(b+2)) where
  lower A := ⟨.loop m (initial.lower A).code (body.lower A).code,
      fun e => ⟨(initial.lower A).noField e,(body.lower A).noField e⟩,
      .loop m (initial.lower A).safe (body.lower A).safe,
      by
        rw [Code.work,Nat.add_mul a,Nat.mul_assoc,Nat.add_mul b 2]
        exact Nat.add_le_add (initial.lower A).work_le (Nat.mul_le_mul_left _
          (Nat.add_le_add (body.lower A).work_le (A.units 2))),by
    intro hc x hx u hu
    have hb : b ≤ A.cap := by rw [Nat.succ_mul] at hc; omega
    let run := Outcome.loop ((initial.lower A).code.run u)
      (fun y => (body.lower A).code.run (u,y))
    have aux (i : ℕ) (le : i ≤ m) :
        I i x ((step x)^[i] (init x)) ∧
        (run i).Good (rel A.repr ((step x)^[i] (init x))) ((a+(i+1)*(b+2))*A.scale) A.peak := by
      induction i with
      | zero =>
        have start := (initial.lower A).spec (by omega) x hx u hu
        refine ⟨hi x hx,(start.pay 1).weaken ?_⟩
        have := A.positive
        simp only [Nat.one_mul, Nat.add_mul, Nat.zero_add]
        omega
      | succ i ih =>
        obtain ⟨inv,r⟩ := ih (by omega)
        have t := (body.lower A).spec hb (x,(step x)^[i] (init x))
          ⟨hx,i,le,inv⟩ (u,(run i).value) ⟨hu,r.ok⟩
        rw [Function.iterate_succ_apply']
        refine ⟨hs i le x hx _ inv,((r.follow t).pay 2).weaken ?_⟩
        rw [Nat.succ_mul (i+1), ← Nat.add_assoc, Nat.add_mul (a+_), Nat.add_mul b]
        have := A.units 2
        omega
    exact (aux m le_rfl).2⟩

end Cert
end BoundedRank
