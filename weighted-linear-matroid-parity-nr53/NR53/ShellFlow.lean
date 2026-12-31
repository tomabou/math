import NR53.ShellScene
import NR53.ReelPost

/-! A lower prefix stores its record indices. The same prefix survives every restriction containing those indices. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}
namespace Scene
variable (s : Scene F)

section

abbrev Trail (m : ℕ) := Point m × List (Fin m)
abbrev Front (m : ℕ) := ℕ → Option (Trail m)
def seen (n : ℕ) (x : s.V) := Reach s.M s.a swap s.p (anchor _) (s.p+n) x

structure Route (n : ℕ) (z : Trail s.m) : Prop where
  hits : s.seen n z.1
  grade : s.a z.1 = s.p+n
  length : z.2.length = n
  sub : ∀ {l : ℕ} (q : Fin l → Fin s.m), (∀ i ∈ z.2, ∃ j, q j = i) →
    ∃ y : Point l, choose q id y = z.1 ∧
      Reach (s.M.submatrix (choose q id) (choose q id)) (s.a ∘ choose q id)
        swap s.p (anchor _) (s.p+n) y

omit [DecidableEq F]
theorem base : s.Route 0 (anchor _,[]) := by
  refine ⟨.start,s.start,rfl,?_⟩
  intro l q _
  exact ⟨anchor _,rfl,.start⟩

theorem rise (x : s.V) {z : Trail s.m} (h : s.Route n z)
    (a : s.a x = s.p+n+1) (e : s.M z.1 (swap x) ≠ 0) :
    s.Route (n+1) (x,slot x ++ z.2) := by
  refine ⟨.step h.hits h.grade a e,a,?_,?_⟩
  · have p : (slot x).length = 1 := by
      rcases x with i|i|(_|_)
      · rfl
      · rfl
      · change s.a (anchor _) = _ at a
        rw [s.start] at a
        omega
      · exact (e (s.col _)).elim
    rw [List.length_append,p,h.length,Nat.add_comm]
  · intro l q cov
    obtain ⟨y,eq⟩ := slot_lift (x := x) q (fun i m => cov _ (List.mem_append_left _ m))
    obtain ⟨u,eu,r⟩ := h.sub q (fun i m => cov _ (List.mem_append_right _ m))
    refine ⟨y,eq,.step r ?_ ?_ ?_⟩
    · simp only [Function.comp_apply,eu,h.grade];rfl
    · simp only [Function.comp_apply,eq,a];rfl
    · simpa only [Matrix.submatrix_apply,choose_swap,eu,eq] using e

theorem level {x : s.V} (e : s.seen n x) : s.a x = s.p+n := by
  unfold seen at e
  generalize h : s.p+n = k at *
  cases e with
  | start => exact s.start
  | step _ _ g _ => exact g

theorem start_only {x : s.V} (e : s.seen 0 x) : x = anchor _ := by
  unfold seen at e
  generalize h : s.p+0 = k at e
  cases e with
  | start => rfl
  | step r _ _ _ =>
    have low {b : ℕ} {u : s.V} (z : Reach s.M s.a swap s.p (anchor _) b u) : s.p ≤ b := by
      induction z with
      | start => exact le_rfl
      | step _ _ _ _ ih => omega
    have := low r
    omega

end

/-! Lower-grade propagation. Each nonzero port pair transmits just one witness even when the original port occurs many times. -/
section

structure At (n : ℕ) (u : Front s.m) : Prop where
  good : ∀ x z, u (addr x) = some z → z.1 = x ∧ s.Route n z
  all : ∀ x, s.seen n x → ∃ z, u (addr x) = some z

structure Contact (n : ℕ) (v : Front s.m) : Prop where
  good : ∀ x z, v (s.port x) = some z → s.Route n z ∧ s.M z.1 x ≠ 0
  all : ∀ x y, s.seen n y → s.M y x ≠ 0 → ∃ z, v (s.port x) = some z

def first : Front s.m :=
  store (fun _ => none) (2*s.m) (some (anchor _,[]))

def localAt (u : Front s.m) := post s.port (fun x => u (addr x)) (positions s.m)
def offer (u : Front s.m) (e : Arc) :=
  if s.grid e.1 e.2 = 0 then none else s.localAt u e.1
def send (n : ℕ) (u : Front s.m) : Front s.m :=
  post Prod.snd (s.offer u) (s.band (s.p+n))
def extend (n : ℕ) (v : Front s.m) (x : s.V) : Option (Trail s.m) :=
  if s.a x = s.p+n+1 then
    (v (s.port (swap x))).map (fun z => (x,slot x ++ z.2))
  else none
def next (n : ℕ) (v : Front s.m) : Front s.m :=
  post addr (s.extend n v) (positions s.m)

omit [DecidableEq F] in
theorem beginAt : s.At 0 s.first := by
  constructor
  · intro x z e
    by_cases b : x = anchor _
    · subst x
      have h : z = (anchor _,[]) := by simpa [first,addr,anchor,eq_comm] using e
      subst z
      exact ⟨rfl,s.base⟩
    · have h : addr x ≠ 2*s.m := @inj s.m |>.ne b
      rw [first,store_other _ _ h] at e
      contradiction
  · intro x r
    rw [s.start_only r]
    exact ⟨_,store_same _ _ _⟩

omit [DecidableEq F] in
theorem token (u x : s.V) : s.grid (s.port u) (s.port x) = s.M u x :=
  s.read u x

omit [DecidableEq F] in
theorem localHit {u : Front s.m} (h : s.At n u)
    {i : ℕ} {z : Trail s.m} (e : s.localAt u i = some z) :
    s.Route n z ∧ s.port z.1 = i := by
  obtain ⟨v,_,a,b⟩ := posted e
  obtain ⟨x,p⟩ := h.good v z b
  exact ⟨p,x.symm ▸ a⟩

theorem sends {u : Front s.m} (h : s.At n u) : s.Contact n (s.send n u) := by
  constructor
  · intro x z e
    obtain ⟨⟨i,j⟩,_,h₂,g⟩ := posted e
    change j = s.port x at h₂
    subst j
    simp only [offer] at g
    split at g
    · contradiction
    · rename_i nz
      obtain ⟨r,b⟩ := s.localHit h g
      exact ⟨r,by rw [← s.token,b];exact nz⟩
  · intro x y path nz
    obtain ⟨z,a⟩ := h.all y path
    obtain ⟨r,b⟩ := filled (b := s.port) (g := fun i => u (addr i)) (allPositions y) a
    have t : s.offer u (s.port y,s.port x) = some r := by
      simp only [offer,s.token,ite_eq_right nz];exact b
    exact filled (b := Prod.snd) (s.cell (s.level path) nz) t

end

/-! Reachability and the exact live markers on the opposite grade follow from a single lower traversal. -/
section

omit [DecidableEq F] in
theorem last {x : s.V} (h : s.seen (n+1) x) : ∃ y, s.seen n y ∧ s.M y (swap x) ≠ 0 := by
  unfold seen at *
  generalize e : s.p+(n+1) = k at h
  cases h with
  | start => omega
  | @step b y _ v _ _ nz =>
    rw [show s.p+n=b by omega]
    exact ⟨y,v,nz⟩

omit [DecidableEq F] in
theorem advance {v : Front s.m} (h : s.Contact n v) : s.At (n+1) (s.next n v) := by
  constructor
  · intro x z e
    obtain ⟨a,_,ea,g⟩ := posted e
    have b := inj ea
    subst a
    unfold extend at g
    split at g
    · rename_i eq
      obtain ⟨d,f,rfl⟩ := Option.map_eq_some_iff.mp g
      obtain ⟨path,u⟩ := h.good _ d f
      exact ⟨rfl,s.rise x path eq u⟩
    · contradiction
  · intro x r
    obtain ⟨y,m,nz⟩ := s.last r
    obtain ⟨u,hu⟩ := h.all _ y m nz
    have b : s.extend n v x = some (x,slot x ++ u.2) := by
      rw [extend,ite_eq_left (show s.a x = s.p+n+1 from s.level r),hu]
      rfl
    exact filled (b := addr) (allPositions x) b

def front : ℕ → Front s.m
  | 0 => s.first
  | n+1 => s.next n (s.send n (front n))
def contacts (n : ℕ) := s.send n (s.front n)

theorem reached (n : ℕ) : s.At n (s.front n) := by
  induction n with
  | zero => exact s.beginAt
  | succ n ih => exact s.advance (s.sends ih)

theorem sent (n : ℕ) : s.Contact n (s.contacts n) :=
  s.sends (s.reached n)

theorem contact_iff {x : s.V} (n : ℕ) :
    (s.contacts n (s.port x)).isSome = true ↔ ∃ y, s.seen n y ∧ s.M y x ≠ 0 := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨a,b⟩ := (s.sent n).good x z e
    exact ⟨z.1,a.hits,b⟩
  · rintro ⟨y,a,b⟩
    exact (s.sent n).all _ _ a b

def activeAt (f : ℕ) (x : s.V) :=
  (s.contacts (2*s.h+1-f-s.p) (s.port x)).isSome

theorem active_eq (h : s.p ≤ 2*s.h+1-f) :
    s.activeAt f = active s.M s.a s.h s.p f := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [activeAt,s.contact_iff,active_iff,live_iff]
  constructor
  · rintro ⟨y,v,nz⟩
    exact ⟨y,(rows_iff h).mpr ⟨by simpa only [seen,Nat.add_sub_of_le h] using v,
      (s.level v).trans (Nat.add_sub_of_le h),
      fun e => nz (e.symm ▸ s.row x)⟩,nz⟩
  · rintro ⟨y,v,nz⟩
    exact ⟨y,by simpa only [seen,Nat.add_sub_of_le h] using ((rows_iff h).mp v).1,nz⟩

end

end Scene

end NR53.Shell
