import LeanGuard

open LeanGuard

/-! ## Primitive prefix lemmas: each decoder consumes a prefix fixed by its result -/

theorem encLE_decLE (w : Nat) (k : Bytes) (h : k.length = w) : encLE w (decLE k) = k := by
  induction k generalizing w with
  | nil => cases w with
    | zero => rfl
    | succ w => simp at h
  | cons b bs ih =>
    cases w with
    | zero => simp at h
    | succ w =>
      simp only [encLE, decLE]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, Nat.div_eq_of_lt b.toNat_lt, Nat.zero_add]
      · rw [show (UInt8.ofNat (b.toNat % 256)) = b by simp]
        rw [ih w (by simpa using h)]
      · exact Nat.zero_lt_of_lt b.toNat_lt

theorem takeN_prefix {w : Nat} {b k r : Bytes} (h : takeN w b = some (k, r)) :
    k.length = w ∧ b = k ++ r := by
  unfold takeN at h
  split at h
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by rw [List.length_take, Nat.min_eq_left ‹w ≤ b.length›], (List.take_append_drop w b).symm⟩
  · simp at h

theorem readLE_prefix {w n : Nat} {b r : Bytes} (h : readLE w b = some (n, r)) :
    b = encLE w n ++ r := by
  unfold readLE at h
  obtain ⟨p, hp, hg⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨k, r1⟩ := p
  simp only at hg
  obtain ⟨hk, hb⟩ := takeN_prefix hp
  obtain ⟨rfl, rfl⟩ := hg
  rw [encLE_decLE w k hk]
  exact hb

theorem mod128_add_mul (c d : Nat) (h : c < 128) : (c + 128 * d) % 128 = c := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem div128_add_mul (c d : Nat) (h : c < 128) : (c + 128 * d) / 128 = d := by
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h, Nat.zero_add]

theorem decCompact_prefix {b : Bytes} {n : Nat} {r : Bytes} (h : decCompact b = some (n, r)) :
    b = encCompact n ++ r := by
  match b with
  | [] => simp [decCompact] at h
  | b0 :: rest =>
    have hb0 : b0.toNat < 256 := b0.toNat_lt
    simp only [decCompact] at h
    by_cases h0 : b0 < 0x80
    · rw [if_pos h0] at h
      obtain ⟨rfl, rfl⟩ := h
      have h0' : b0.toNat < 0x80 := h0
      rw [show encCompact b0.toNat = [b0] by
        unfold encCompact
        rw [if_pos h0']
        simp]
      rfl
    · rw [if_neg h0] at h
      match rest with
      | [] => simp at h
      | b1 :: rest2 =>
        have hb1 : b1.toNat < 256 := b1.toNat_lt
        simp only at h
        by_cases h1 : b1 < 0x80
        · rw [if_pos h1] at h
          by_cases h1z : b1 = 0
          · rw [if_pos h1z] at h
            simp at h
          · rw [if_neg h1z] at h
            obtain ⟨rfl, rfl⟩ := h
            have h0' : 0x80 ≤ b0.toNat := by
              have : ¬ b0.toNat < 0x80 := h0
              omega
            have h1' : b1.toNat < 0x80 := h1
            have h1z' : b1.toNat ≠ 0 := by
              intro hz
              exact h1z (UInt8.toNat_inj.mp (by simp [hz]))
            rw [show encCompact (b0.toNat - 0x80 + 128 * b1.toNat) = [b0, b1] by
              unfold encCompact
              rw [if_neg (by omega : ¬ b0.toNat - 0x80 + 128 * b1.toNat < 0x80)]
              rw [if_pos (by omega : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000)]
              have e0 : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by
                rw [mod128_add_mul _ _ (by omega)]
                omega
              have e1 : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by
                rw [div128_add_mul _ _ (by omega)]
              rw [e0, e1, UInt8.ofNat_toNat, UInt8.ofNat_toNat]]
            rfl
        · rw [if_neg h1] at h
          match rest2 with
          | [] => simp at h
          | b2 :: rest3 =>
            have hb2 : b2.toNat < 256 := b2.toNat_lt
            simp only at h
            by_cases h2 : b2 = 0 ∨ b2 > 3
            · rw [if_pos h2] at h
              simp at h
            · rw [if_neg h2] at h
              obtain ⟨rfl, rfl⟩ := h
              have h0' : 0x80 ≤ b0.toNat := by
                have : ¬ b0.toNat < 0x80 := h0
                omega
              have h1' : 0x80 ≤ b1.toNat := by
                have : ¬ b1.toNat < 0x80 := h1
                omega
              have h2nz : b2.toNat ≠ 0 := by
                intro hz
                apply h2
                left
                exact UInt8.toNat_inj.mp (by simp [hz])
              have h2le : b2.toNat ≤ 3 := by
                have : ¬ b2.toNat > 3 := by
                  intro hx
                  exact h2 (Or.inr hx)
                omega
              rw [show encCompact (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) = [b0, b1, b2] by
                unfold encCompact
                rw [if_neg (by omega : ¬ b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80)]
                rw [if_neg (by omega : ¬ b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000)]
                have hn : b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat
                    = (b0.toNat - 0x80) + 128 * ((b1.toNat - 0x80) + 128 * b2.toNat) := by omega
                have e0 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128 = b0.toNat := by
                  rw [hn, mod128_add_mul _ _ (by omega)]
                  omega
                have e1 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by
                  rw [hn, div128_add_mul _ _ (by omega), mod128_add_mul _ _ (by omega)]
                  omega
                have e2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384 = b2.toNat := by
                  have hn2 : b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat
                      = (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)) + 16384 * b2.toNat := rfl
                  rw [hn2, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
                rw [e0, e1, e2, UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat]]
              rfl

/-! ## Encoders for the composite structures -/

def encodeIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

def encodeBody (hdr : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  encLE 1 hdr.numSig ++ encLE 1 hdr.numROSigned ++ encLE 1 hdr.numROUnsigned ++
    encCompact keys.length ++ keys.flatten ++ bh ++ encCompact ixs.length ++ (ixs.map encodeIx).flatten

def msgEnc (m : Msg) : Bytes :=
  (bif m.versioned then [0x80] else []) ++ encodeBody m.header m.keys m.blockhash m.ixs ++
    (bif m.versioned then [0] else [])

theorem map_ofNat_toNat (l : Bytes) : (l.map UInt8.toNat).map UInt8.ofNat = l := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [UInt8.ofNat_toNat, ih]

theorem map_comp_ofNat_toNat (l : Bytes) : List.map (UInt8.ofNat ∘ UInt8.toNat) l = l := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [UInt8.ofNat_toNat, ih]

theorem encCompact_zero : encCompact 0 = [0] := by
  unfold encCompact
  rw [if_pos (by decide)]
  rfl

/-! ## readIx -/

theorem readIx_prefix {r : Bytes} {ix : CIx} {r1 : Bytes} (h : readIx r = some (ix, r1)) :
    r = encodeIx ix ++ r1 := by
  unfold readIx at h
  cases h1 : readLE 1 r with
  | none => simp [h1] at h
  | some q =>
    obtain ⟨p, r2⟩ := q
    simp only [h1, Bind.bind, Option.bind] at h
    cases h2 : decCompact r2 with
    | none => simp [h2] at h
    | some q =>
      obtain ⟨na, r3⟩ := q
      simp only [h2, Bind.bind, Option.bind] at h
      cases h3 : takeN na r3 with
      | none => simp [h3] at h
      | some q =>
        obtain ⟨as, r4⟩ := q
        simp only [h3, Bind.bind, Option.bind] at h
        cases h4 : decCompact r4 with
        | none => simp [h4] at h
        | some q =>
          obtain ⟨nd, r5⟩ := q
          simp only [h4, Bind.bind, Option.bind] at h
          cases h5 : takeN nd r5 with
          | none => simp [h5] at h
          | some q =>
            obtain ⟨d, r6⟩ := q
            simp only [h5, Bind.bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
            have ha : na = as.length := (takeN_prefix h3).1.symm
            have hd : nd = d.length := (takeN_prefix h5).1.symm
            rw [readLE_prefix h1, decCompact_prefix h2, (takeN_prefix h3).2,
              decCompact_prefix h4, (takeN_prefix h5).2, ha, hd]
            simp only [encodeIx, List.length_map, List.map_map, map_comp_ofNat_toNat, List.append_assoc]

/-! ## readIxs -/

theorem readIxs_prefix : ∀ (n : Nat) {r : Bytes} {ixs : List CIx} {r1 : Bytes},
    readIxs n r = some (ixs, r1) → ixs.length = n ∧ r = (ixs.map encodeIx).flatten ++ r1
  | 0, r, ixs, r1, h => by
    simp [readIxs] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, r, ixs, r1, h => by
    unfold readIxs at h
    cases h1 : readIx r with
    | none => simp [h1] at h
    | some q =>
      obtain ⟨ix, r2⟩ := q
      simp only [h1, Bind.bind, Option.bind] at h
      cases h2 : readIxs n r2 with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨ixs', r3⟩ := q
        simp only [h2, Bind.bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlen, hp⟩ := readIxs_prefix n h2
        refine ⟨by simp [hlen], ?_⟩
        rw [readIx_prefix h1, hp]
        simp [List.map_cons, List.flatten_cons]

/-! ## readKeys -/

theorem readKeys_prefix : ∀ (n : Nat) {r : Bytes} {ks : List Pubkey} {r1 : Bytes},
    readKeys n r = some (ks, r1) → ks.length = n ∧ (∀ k ∈ ks, k.length = 32) ∧ r = ks.flatten ++ r1
  | 0, r, ks, r1, h => by
    simp [readKeys] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp, rfl⟩
  | n + 1, r, ks, r1, h => by
    unfold readKeys at h
    cases h1 : takeN 32 r with
    | none => simp [h1] at h
    | some q =>
      obtain ⟨k, r2⟩ := q
      simp only [h1, Bind.bind, Option.bind] at h
      cases h2 : readKeys n r2 with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨ks', r3⟩ := q
        simp only [h2, Bind.bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlen, hall, hp⟩ := readKeys_prefix n h2
        obtain ⟨hkl, hkr⟩ := takeN_prefix h1
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hkl
          · exact hall x hx
        · rw [hkr, hp]
          simp [List.flatten_cons]

/-! ## decodeBody -/

theorem decodeBody_prefix {r : Bytes} {hdr : Header} {keys : List Pubkey} {bh : Bytes} {ixs : List CIx} {rest : Bytes}
    (h : decodeBody r = some (hdr, keys, bh, ixs, rest)) :
    r = encodeBody hdr keys bh ixs ++ rest := by
  unfold decodeBody at h
  cases h1 : readLE 1 r with
  | none => simp [h1] at h
  | some q =>
    obtain ⟨s, r1⟩ := q
    simp only [h1, Bind.bind, Option.bind] at h
    cases h2 : readLE 1 r1 with
    | none => simp [h2] at h
    | some q =>
      obtain ⟨ros, r2⟩ := q
      simp only [h2, Bind.bind, Option.bind] at h
      cases h3 : readLE 1 r2 with
      | none => simp [h3] at h
      | some q =>
        obtain ⟨rou, r3⟩ := q
        simp only [h3, Bind.bind, Option.bind] at h
        cases h4 : decCompact r3 with
        | none => simp [h4] at h
        | some q =>
          obtain ⟨nk, r4⟩ := q
          simp only [h4, Bind.bind, Option.bind] at h
          cases h5 : readKeys nk r4 with
          | none => simp [h5] at h
          | some q =>
            obtain ⟨ks, r5⟩ := q
            simp only [h5, Bind.bind, Option.bind] at h
            cases h6 : takeN 32 r5 with
            | none => simp [h6] at h
            | some q =>
              obtain ⟨bhz, r6⟩ := q
              simp only [h6, Bind.bind, Option.bind] at h
              cases h7 : decCompact r6 with
              | none => simp [h7] at h
              | some q =>
                obtain ⟨ni, r7⟩ := q
                simp only [h7, Bind.bind, Option.bind] at h
                cases h8 : readIxs ni r7 with
                | none => simp [h8] at h
                | some q =>
                  obtain ⟨ixs', r8⟩ := q
                  simp only [h8, Bind.bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  have hnk : nk = ks.length := (readKeys_prefix nk h5).1.symm
                  have hni : ni = ixs'.length := (readIxs_prefix ni h8).1.symm
                  rw [readLE_prefix h1, readLE_prefix h2, readLE_prefix h3, decCompact_prefix h4,
                    (readKeys_prefix nk h5).2.2, (takeN_prefix h6).2, decCompact_prefix h7,
                    (readIxs_prefix ni h8).2, hnk, hni]
                  simp [encodeBody]

/-! ## decodeMessage -/

theorem decodeMessage_prefix {b : Bytes} {m : Msg} (h : decodeMessage b = .ok m) :
    b = msgEnc m := by
  unfold decodeMessage at h
  cases b with
  | nil =>
    simp only [Bind.bind, Except.bind] at h
    simp at h
  | cons b0 r0 =>
    simp only at h
    by_cases hb : b0 < 0x80
    · rw [if_pos hb] at h
      simp only [pure, Except.pure, Bind.bind, Except.bind] at h
      cases hd : decodeBody (b0 :: r0) with
      | none => simp [need, hd] at h
      | some q =>
        obtain ⟨hdr, keys, bh, ixs, rest⟩ := q
        simp only [hd, need, Bind.bind, Except.bind] at h
        cases rest with
        | cons x xs => simp [Bind.bind, Except.bind] at h
        | nil =>
          simp [Bind.bind, Except.bind] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          rw [decodeBody_prefix hd]
          simp [msgEnc]
    · rw [if_neg hb] at h
      by_cases h8 : b0 = 0x80
      · rw [if_pos h8] at h
        simp only [pure, Except.pure, Bind.bind, Except.bind] at h
        cases hd : decodeBody r0 with
        | none => simp [need, hd] at h
        | some q =>
          obtain ⟨hdr, keys, bh, ixs, rest⟩ := q
          simp only [hd, need, Bind.bind, Except.bind] at h
          cases hl : lookupsTail rest with
          | error e => simp [hl] at h
          | ok u =>
            simp only [hl, pure, Except.pure, Except.ok.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            unfold lookupsTail at hl
            cases h9 : decCompact rest with
            | none => simp [h9] at hl
            | some q =>
              obtain ⟨k, r9⟩ := q
              cases k with
              | succ k =>
                simp [h9] at hl
              | zero =>
                cases r9 with
                | cons y ys => simp [h9] at hl
                | nil =>
                  have hrest : rest = [0] := by
                    have := decCompact_prefix h9
                    rw [this]
                    simp [encCompact_zero]
                  rw [decodeBody_prefix hd, hrest, h8]
                  simp [msgEnc]
      · rw [if_neg h8] at h
        simp [Bind.bind, Except.bind] at h

/-! ## decodeTx -/

theorem decodeTx_parts {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs, sigs.length = 64 * m.header.numSig ∧ b = encCompact m.header.numSig ++ sigs ++ msgEnc m := by
  unfold decodeTx at h
  cases h1 : decCompact b with
  | none => simp [need, h1, Bind.bind, Except.bind] at h
  | some q =>
    obtain ⟨ns, r⟩ := q
    simp only [h1, need, Bind.bind, Except.bind] at h
    cases h2 : takeN (64 * ns) r with
    | none => simp [h2] at h
    | some q =>
      obtain ⟨sigs, body⟩ := q
      simp only [h2, Bind.bind, Except.bind] at h
      cases h3 : decodeMessage body with
      | error e => simp [h3] at h
      | ok m' =>
        simp only [h3, Bind.bind, Except.bind] at h
        split at h
        · simp at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          obtain ⟨rfl⟩ := h
          have hns : ns = m.header.numSig := by omega
          refine ⟨sigs, ?_, ?_⟩
          · rw [(takeN_prefix h2).1, hns]
          · rw [decCompact_prefix h1, (takeN_prefix h2).2, decodeMessage_prefix h3, hns]
            simp [List.append_assoc]

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hs, hb⟩ := decodeTx_parts h
  obtain ⟨sigs', hs', hb'⟩ := decodeTx_parts h'
  exact ⟨sigs, sigs', msgEnc m, hs, hs', hb, hb'⟩
