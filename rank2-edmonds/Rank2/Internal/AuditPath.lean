import Rank2.Internal.AuditRoute

/-! Linear-time path queries on an explicit forest. A permitted set
may truncate the path. The endpoint then provides the requested
boundary edge, unless it is the prescribed root. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Grow
open Expose.Play Internal Internal.Cut

variable {m n f : ℕ} {X Y : Set (Fin m)} {p : Parent m} {t v r : Fin m}
    {w : Route m} {E : Relation m}

theorem Path.trail (hp : Path p Y t v n w) (hn : n ≤ m) :
    Expose.Play.Trail (back p) Y t v n := by
  induction n generalizing v with
  | zero =>
    have he : t = v := hp.first.symm.trans (hp.last 0 rfl)
    rw [he]
    exact .here _ ((hp.last 0 rfl) ▸ hp.inside _ le_rfl)
  | succ n ih =>
    let i : Fin m := ⟨n,hn⟩
    have hq : Path p Y t (w i.castSucc) n w :=
      ⟨hp.first,fun j hj => congrArg w (Fin.ext hj),
        fun j hj => hp.inside _ (by omega),fun j hj => hp.edge _ (by omega)⟩
    have h₀ := hp.inside i.castSucc (Nat.le_succ n)
    have h₁ := hp.inside i.succ (le_rfl)
    have he := hp.edge i (Nat.lt_succ_self _)
    rw [hp.last i.succ rfl] at h₁ he
    exact (ih hq (by omega)).append (.step h₀ he (.here _ h₁))

theorem Forest.back_link (s : Forest E {r} X p)
    (hs : ∀ i ∈ X, ∀ j ∈ X, E i j → E j i) (h : back p t v) : E t v := by
  obtain ⟨hv,ht,he⟩ := s.arrow h
  exact hs _ hv _ ht he

variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def route (m : ℕ) : (k : ℕ) → k ≤ m → Code (Call m) (Reply m)
  | 0,_ => origin m
  | k+1,h => .keep (route m k (by omega)) (proceed ⟨k,h⟩)

theorem route_ok (g : Gauge K) (ht : Expose.Play.Trail (back p) X t r f)
    (hy : t ∈ Y) (k : ℕ) (hk : k ≤ m) :
    ∃ n v w l, n ≤ k ∧ n+l = f ∧ Path p Y t v n w ∧
      Expose.Play.Trail (back p) X v r l ∧ (n < k → ¬(v ≠ r ∧ p v ∈ Y)) ∧
      Cost g (route m k hk) (query p Y t r) (report n v w) (2*m+3+k*20) 0 := by
  induction k with
  | zero =>
    rw [route,zero_mul,add_zero]
    exact ⟨0,t,_,f,le_rfl,zero_add _,Path.initial _ hy,ht,fun h => (Nat.lt_irrefl _ h).elim,
      origin_ok ..⟩
  | succ k ih =>
    obtain ⟨n,v,w,l,hk',hl,hp,hu,hb,hc⟩ := ih (by omega)
    rw [route,Nat.succ_mul k]
    by_cases hnext : v ≠ r ∧ p v ∈ Y
    · have he : n = k := Nat.le_antisymm hk' (le_of_not_gt fun h => hb h hnext)
      subst n
      obtain ⟨d,hd,hr⟩ := consume hu hnext.1
      have hs : back p v (p v) := by
        cases hu with
        | here => exact (hnext.1 rfl).elim
        | step _ he h =>
          have hv := ((arc_iff ..).mp he).1
          rw [hv]; exact he
      have hw := proceed_move g t ⟨k,hk⟩ w hnext.1 hnext.2
      exact ⟨_,_,_,d,le_rfl,by omega,hp.next hk hs hnext.2,hr,fun h => (Nat.lt_irrefl _ h).elim,
        (hc.keep hw).weaken (by omega) le_rfl⟩
    exact ⟨n,v,w,l,by omega,hl,hp,hu,fun _ => hnext,(hc.keep
      (proceed_wait g t ⟨k,hk⟩ n w hnext)).weaken (by omega) le_rfl⟩

def follow (m : ℕ) := route m m le_rfl

theorem follow_ok (g : Gauge K) (s : Forest E {r} X p)
    (ht : t ∈ X) (hy : t ∈ Y) :
    ∃ n v w, n ≤ m ∧ Path p Y t v n w ∧ (v = r ∨ p v ∉ Y ∧ back p v (p v)) ∧
      Cost g (follow m) (query p Y t r) (report n v w) (22*m+3) 0 := by
  obtain ⟨f,hf,hs⟩ := chain s.reaches (s.roots rfl) ht
  obtain ⟨n,v,w,l,hn,hl,hp,hu,hb,hc⟩ := route_ok g hs hy m le_rfl
  refine ⟨n,v,w,hn,hp,?_,hc.weaken (by omega) le_rfl⟩
  cases hu with
  | here => exact .inl rfl
  | step _ he h =>
    have hv := ((arc_iff ..).mp he).1
    by_cases hvr : v = r
    · exact .inl hvr
    exact .inr ⟨fun hy => hb (by omega) ⟨hvr,hy⟩,hv.symm ▸ he⟩

theorem to_root (g : Gauge K) (s : Forest E {r} X p) (ht : t ∈ X)
    (hs : ∀ i ∈ X, ∀ j ∈ X, E i j → E j i) :
    ∃ n w, n ≤ m ∧ Path p X t r n w ∧ Expose.Play.Trail E X t r n ∧
      Cost g (follow m) (query p X t r) (report n r w) (22*m+3) 0 := by
  obtain ⟨n,v,w,hn,hp,he,hc⟩ := follow_ok g s ht ht
  have hv : v = r := he.resolve_right fun h => h.1 (s.arrow h.2).1
  subst v
  exact ⟨n,w,hn,hp,(hp.trail hn).mono (fun _ _ h => s.back_link hs h),hc⟩

theorem to_boundary (g : Gauge K) (s : Forest E {r} Set.univ p) (ht : t ∉ X)
    (hs : ∀ {i j}, E i j → E j i) :
    ∃ v n w, n ≤ m ∧ Path p Xᶜ t v n w ∧ Expose.Play.Trail E Xᶜ t v n ∧
      (v = r ∨ p v ∈ X ∧ E v (p v)) ∧
      Cost g (follow m) (query p Xᶜ t r) (report n v w) (22*m+3) 0 := by
  obtain ⟨n,v,w,hn,hp,he,hc⟩ := follow_ok (Y := Xᶜ) g s (Set.mem_univ t) ht
  refine ⟨v,n,w,hn,hp,(hp.trail hn).mono (fun _ _ h => hs (s.arrow h).2.2),?_,hc⟩
  exact he.imp_right fun h => ⟨not_not.mp h.1,hs (s.arrow h.2).2.2⟩

end Rank2.Audit.Grow
