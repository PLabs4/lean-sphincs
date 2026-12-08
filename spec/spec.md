# leanSphincs

TBD

## Sizes

| Item        | Size                                       |
|-------------|--------------------------------------------|
| Public key  | 36 bytes                                   |
| Private key | 32 bytes (a random seed), plus the profile |
| Message     | 36 bytes (all messages have this length)   |
| Signature   | 5,826 bytes                                |

## Functions

```
keygen(seed, profile)                  -> (public_key, private_key)
sign(private_key, message)             -> signature
verify(public_key, message, signature) -> true or false
```

- `keygen`: `seed` is 32 random bytes. `profile` is `standard` or `automated` (see below).
- `sign`: the same key and message always give the same signature.
- `verify`: returns `false` if a length is wrong or the signature is not valid.
