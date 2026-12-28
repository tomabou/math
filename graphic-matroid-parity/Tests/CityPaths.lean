import Tests.DirectPath
import GMP.Time.Search.CityPhase

/-!
# A directed walk stays at one site

An internal pin on a walk has an incoming arc and an outgoing arc.
It cannot be a pole, so it determines a single site for both arcs.
-/

namespace GMP.Search.City

open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot

variable {a : Station} {Z : State} {lives : Signal → Prop} {i j : ℕ} {u v : Signal}
  {α β : Pin} {xs : List Pin}

theorem Roster.ids (w : Roster a Z lives) (i : ℕ) (s : i ≤ a.K) :
    ∀ p ∈ (Z.office i).z.history, ∀ l ∈ (Z.office i).z.history,
      p.src = l.src → p.id = l.id → p = l := by
  intro p m l n
  obtain ⟨u,h,_,rfl⟩ := (w.listed i s p).mp m
  obtain ⟨v,k,_,rfl⟩ := (w.listed i s l).mp n
  intro e f
  have t : u.pin = v.pin := congrArg₂ Pin.pole e f
  exact congrArg (a.signal i) (w.keys h k t)

private def Marked (a : Station) (Z : State) (lives : Signal → Prop) (i : ℕ)
    (b : Bool) (α : Pin) :=
  (Z.atSite i).live α ∨ ∃ u, lives u ∧ a.visits u i ∧ u.2.1 = b ∧ α = u.pin

private theorem marked_arc (w : Roster a Z lives) (s : i ≤ a.K)
    (d : direct (Z.office i).z (Z.office i).E α β) :
    Marked a Z lives i true α ∧ Marked a Z lives i false β := by
  rcases d with ⟨_,n,r⟩|⟨p,m,t⟩
  · exact ((w.stable.good i s).wired.good.active n r).imp Or.inl Or.inl
  obtain ⟨f,h,k,rfl⟩ := (w.listed i s p).mp m
  change (if f.2.1 then Print.source f.id _ else Print.sink f.id _) α β at t
  cases e : f.2.1 with
  | true =>
    rw [ite_eq_left e] at t
    exact ⟨.inr ⟨f,h,k,e,by rw [Signal.pin,e]; exact t.1⟩,.inl (w.assigned h k t.2)⟩
  | false =>
    rw [e,ite_eq_right (by decide)] at t
    exact ⟨.inl (w.assigned h k t.1),.inr ⟨f,h,k,e,by rw [Signal.pin,e]; exact t.2⟩⟩

private theorem common_site (w : Roster a Z lives) (s : i ≤ a.K) (t : j ≤ a.K)
    (x : Marked a Z lives i false α) (y : Marked a Z lives j true α) :
    i = j := by
  rcases x with d|⟨u,h,_,e,rfl⟩ <;> rcases y with r|⟨v,k,_,f,b⟩
  · exact (w.stable.owner s d).trans (w.stable.owner t r).symm
  · exact ((live_pair d).1 (b.symm ▸ onPin v)).elim
  · exact ((live_pair r).1 (onPin u)).elim
  · exact (Bool.false_ne_true (e.symm.trans
      ((congrArg (fun z : Signal => z.2.1) (w.keys h k b)).trans f))).elim

private theorem marked_visit {b : Bool} (w : Roster a Z lives) (h : lives u)
    (t : Marked a Z lives i b u.pin) : a.visits u i := by
  rcases t with d|⟨v,k,r,_,l⟩
  · exact ((live_pair d).1 (onPin u)).elim
  rwa [w.keys h k l]

private theorem at_one_site (w : Roster a Z lives)
    (d : Steps (Arcs a Z) α xs β) :
    ∃ i ≤ a.K, Marked a Z lives i true α ∧ Marked a Z lives i false β ∧
      Steps (direct (Z.office i).z (Z.office i).E) α xs β := by
  induction d with
  | one e =>
    obtain ⟨i,s,q⟩ := e
    obtain ⟨l,r⟩ := marked_arc w s q
    exact ⟨i,s,l,r,.one q⟩
  | step _ e ih =>
    obtain ⟨i,s,l,r,p⟩ := ih
    obtain ⟨j,t,q⟩ := e
    obtain ⟨l',r'⟩ := marked_arc w t q
    have ij := common_site w s t r l'
    subst j
    exact ⟨i,s,l,r',.step p q⟩

private theorem in_city (s : i ≤ a.K)
    (d : Steps (direct (Z.office i).z (Z.office i).E) α xs β) :
    Steps (Arcs a Z) α xs β := by
  induction d with
  | one e => exact .one ⟨i,s,e⟩
  | step _ e ih => exact .step ih ⟨i,s,e⟩

theorem Roster.steps_iff (w : Roster a Z lives) (h : lives u) (k : lives v)
    (e : u.2.1 = true) (f : v.2.1 = false) {xs : List Pin} :
    Steps (Arcs a Z) u.pin xs v.pin ↔ ∃ i, a.visits u i ∧ a.visits v i ∧
      Site.Simple.Via (Z.office i).z.site
        ((Z.office i).E (a.signal i u)) ((Z.office i).E (a.signal i v)) xs := by
  have here (i : ℕ) (m : a.visits u i) (n : a.visits v i) :
      Steps (direct (Z.office i).z (Z.office i).E) u.pin xs v.pin ↔
        Site.Simple.Via (Z.office i).z.site
          ((Z.office i).E (a.signal i u)) ((Z.office i).E (a.signal i v)) xs := by
    have s := w.env.bound m
    rw [Signal.pin,e,Signal.pin,f]
    exact (w.stable.good i s).wired.direct_iff (w.ids i s) (w.piece h m) (w.piece k n) e f
  constructor
  · intro q
    obtain ⟨i,_,l,r,t⟩ := at_one_site w q
    have m := marked_visit w h l
    have n := marked_visit w k r
    exact ⟨i,m,n,(here i m n).mp t⟩
  · rintro ⟨i,m,n,t⟩
    exact in_city (w.env.bound m) ((here i m n).mpr t)

end GMP.Search.City
