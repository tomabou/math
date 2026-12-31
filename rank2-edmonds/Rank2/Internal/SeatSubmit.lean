import Rank2.Internal.SeatPartner

/-!
# Publishing a restriction without gathering a new weight vector

Keep the original local table throughout publication. Each operation
uses the passed slot address, already known to be occupied. This frees
the tabulation budget for charging the scan of all local addresses.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

variable {σ : Type} {b : Book m σ K} {H : Flat q K} {h : ℕ}

def entry (s : Layout m q) (L : Route q) (x : σ) (u : Position s) : Clause m σ :=
  ⟨edge s L u,x⟩

def submit (s : Layout m q) (L : Route q) (x : σ) :
    List (Position s) → Page m σ →
      Flow (Book.Stack m (Line q)) (Book.Stack m (Line q)) (Page m σ)
  | [],a => ret a
  | u::l,a =>
    ((retrieve (W:=File m) s L u).bind (fun e => Book.applyOne a ⟨e,x⟩ u.val)).bind (submit s L x l)

def equations (s : Layout m q) (H : Flat q K) (l : List (Position s)) (v : Line m → K) :=
  ∀ u ∈ l, (s.rule H (pin s u)).Holds v

def issued (s : Layout m q) (H : Flat q K) (x : σ) (l : List (Position s))
    (r : Clause m σ) (c : K) :=
  ∃ u ∈ l, r = entry s H.toRoute x u ∧ c = H.wt u.val

theorem submit_ok (s : Layout m q) (x : σ) (hb : b.Sound g h)
    (hv : H.Valid) (hc : ∀ i, height g (H.wt i) ≤ h) (l : List (Position s)) :
    ∃ b', b.Added b' g h (equations s H l) (issued s H x l) ∧
      Holds (submit s H.toRoute x l b.page) (height g)
        (H.wt,b.file) (H.wt,b'.file) b'.page
        (l.length*42+(58*m+2)*(b.left-b'.left)) (Flat.tax m h) := by
  induction l generalizing b with
  | nil =>
    refine ⟨b,⟨hb,le_rfl,fun _ _ h => ⟨h,rfl⟩,?_,by simp [equations]⟩,
      (ret_spec b.page _ _).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
    intro i r he hu; rw [he] at hu; contradiction
  | cons u l ih =>
    have hl : (entry s H.toRoute x u).ends.link = true ↔ H.wt u.val ≠ 0 := by
      simp [entry,edge,hv.nz]
    obtain ⟨b₁,h₁,c₁⟩ := Book.applyOne_ok hb H.wt u.val hc hl
    have e₁ := h₁.added hb (hc _) hl
    have hh := (Flat.ticket m h).2.1
    have hu := (retrieve_ok (W:=File m) s u b.file hv hc).bind
      (f:=fun e => Book.applyOne b.page ⟨e,x⟩ u.val) c₁
    obtain ⟨b₂,e₂,c₂⟩ := ih e₁.sound
    refine ⟨b₂,(e₁.chain e₂).map ?_ ?_,
      (hu.bind (f:=submit s H.toRoute x l) c₂).weaken ?_ (by omega)⟩
    · intro v
      simp [equations,entry,edge_eq,rule,weight,pin_index]
    · intro r y hy
      rcases hy with hh|⟨j,hj,hr,he⟩
      · exact ⟨u,List.mem_cons_self,hh⟩
      · exact ⟨j,List.mem_cons_of_mem _ hj,hr,he⟩
    · have eq : b.left - b₂.left = (b.left-b₁.left)+(b₁.left-b₂.left) := by
        have := e₁.le; have := e₂.le; omega
      rw [List.length_cons,eq,Nat.mul_add];omega

omit [DecidableEq K] in
theorem complete (s : Layout m q) (H : Flat q K) (v : Line m → K) :
    equations s H (positions s) v ↔ ∀ a, (s.rule H a).Holds v := by
  constructor
  · intro he a
    obtain ⟨u,rfl⟩ := onto s a
    exact he u (mem_positions s u)
  exact fun he u _ => he (pin s u)

end Rank2.Local.Layout.Seat
