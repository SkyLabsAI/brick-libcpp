/**
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 */

// Driver for the specifications in this directory: cpp2v only keeps what is
// reachable from this file, so it must use everything that they rely on.
#include <pthread.h>

namespace driver {
using ::pthread_create;
using ::pthread_equal;
using ::pthread_join;
using ::pthread_mutex_destroy;
using ::pthread_mutex_init;
using ::pthread_mutex_lock;
using ::pthread_mutex_trylock;
using ::pthread_mutex_unlock;
using ::pthread_self;
}
