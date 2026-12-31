import NR53.Prefers
import NR53.Steer

/-! Reading the preferred guide from the paid scan itself. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution}
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n} {t : ℕ}

theorem light_pref (x : Data F) (u : Mem ℕ) (n : ℕ) (v : ℕ × ℕ × F) (k : ℕ) :
    let c := light x u n v k (zeroCard k)
    c.1.2.2 → c.1.1 = k := by
  simp only [light,zeroCard,↓reduceIte]
  split_ifs <;> simp_all

theorem first_pref (d : InputOK R x) (u : Presents R x (setup x) s) :
    Priority E s.rooms := by
  intro k h _
  have q := u.get d (R.hub k)
  rw [R.own] at q
  have v := q.wide.mpr h
  apply Fin.ext
  rw [← q.pin]
  have f : ∃ i < x.1.1, x.2.1 i = (R.hub k).val ∧
      lookup x (setup x) (R.hub k).val = (setup x).2.2 i := by
    have y : x.2.1 (R.hub k).val = (R.hub k).val := by rw [d.hub,R.own]
    rcases bucket_good x.2.1 (fun _ => true) x.1.2 (R.hub k).val with
      ⟨g,_⟩|⟨j,m,_,l,a⟩
    · exact ⟨_,d.length.symm ▸ (R.hub k).isLt,y,by simp [lookup,slot,y,setup,g]⟩
    · exact ⟨j,(m.trans_le d.bound).trans_eq d.length.symm,l,by simp [lookup,slot,y,setup,a]⟩
  obtain ⟨j,m,l,y⟩ := f
  rw [y] at v ⊢
  simp only [setup,tab_in _ _ m,l] at v ⊢
  exact light_pref _ _ _ _ _ v

theorem ranked_scan [Fintype H] (d : InputOK R x) :
    ∃ E : R.Resolution, ∃ g : Guide E, Shows (steer x) g ∧ Prefer g := by
  obtain ⟨E,w⟩ := R.visible_resolution
  by_cases e : 0 < n
  · obtain ⟨s,h,p⟩ := trajectory d E e
    have u := h.sealed_result (cover e)
    have z : duration n (small n x.1.2).card = count x := by
      rw [duration,count,small_card d.bound,d.length]
    rw [z] at u
    have m := (first_pref (E := E) d (s := s 0) (p 0)).trajectory h (count x)
    have y := p (count x)
    exact ⟨E,u.guide w,⟨y.marks d u w,y.flags d u w,y.speeds d u w,y.factors d u w⟩,m.guide u w⟩
  obtain ⟨C,g,t⟩ := steered d
  exact ⟨C,g,t,fun k => (e (lt_of_le_of_lt (Nat.zero_le _) (R.hub k).isLt)).elim⟩

end NR53.Front
