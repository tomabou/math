import GeneralMatching.Launch.Prices

/-! マッチングの辺の走査。所属の照会を両端でそれぞれ一回ずつ行う。 -/
namespace GM.Launch.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit Walk
noncomputable section

abbrev Input := ℕ × Files × Atlas

def endpoint {f : Triple → ℕ} (pick : Code ℝ f) :
    Code ℝ (fun x : Input × ℕ => Launch.endpoint f x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let v := ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq Search.P.load).seq pick
  ((arg.fst.fst.pair (arg.fst.snd.snd.pair v)).seq Owner.P.owner).pair arg.snd

def contacts : Code ℝ (fun x : Input × List ℕ =>
    Launch.contacts x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  (GM.P.each (endpoint arg.fst)).append (GM.P.each (endpoint arg.snd.fst))

def mates : Code ℝ (fun x : Input × List ℕ =>
    Launch.mates x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  (arg.fst.fst.pair contacts).seq Trie.P.table

theorem endpoint_time {f : Triple → ℕ} (pick : Code ℝ f) (cost : ∀ u, pick.time u ≤ 10)
    (n : ℕ) (b : Files) (t : Atlas) (e : ℕ) :
    (endpoint pick).time ((n,b,t),e) ≤ 400*square n := by
  have := cost (Search.load n b e)
  have := Search.P.load_time n b e
  have := Owner.P.owner_time n t (f (Search.load n b e))
  have := square_le n
  unfold endpoint; scalar_time; unfold square at *; omega

theorem contacts_time (n : ℕ) (b : Files) (t : Atlas) (M : List ℕ) :
    contacts.time ((n,b,t),M) ≤ 960*square n*M.length+25 := by
  have := GM.P.each_time (endpoint arg.fst) (n,b,t) M (400*square n)
    (fun i _ => endpoint_time _ (by intros; scalar_time; omega) n b t i)
  have := GM.P.each_time (endpoint arg.snd.fst) (n,b,t) M (400*square n)
    (fun i _ => endpoint_time _ (by intros; scalar_time; omega) n b t i)
  have := Nat.mul_le_mul_right M.length (square_pos n)
  unfold contacts
  apply le_trans (append_le _ _ _)
  simp only [Nat.add_mul,List.length_map,Nat.one_mul,Nat.mul_assoc] at *
  omega

theorem mates_time (n : ℕ) (b : Files) (t : Atlas) (M : List ℕ) :
    mates.time ((n,b,t),M) ≤ 1450*square n*M.length+50 := by
  have := contacts_time n b t M
  have h := Trie.P.table_time (W:=ℝ) n (Launch.contacts n b t M)
  simp only [Launch.contacts,List.length_map,List.length_append] at h
  have := Nat.mul_le_mul_right M.length (square_le n)
  unfold mates; scalar_time
  simp only [Launch.contacts,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at *
  omega

end
end GM.Launch.P
